import std/[json, sets, os, strutils]
import ir, fromjson, program, eval, floatmode, par

let libraryRoutines {.used.} = [
    cast[pointer](cgPost), cast[pointer](cgNum), cast[pointer](cgSym), cast[pointer](cgStyled),
    cast[pointer](cgStr), cast[pointer](cgNotBeside), cast[pointer](cgIdentityFor),
    cast[pointer](cgRel), cast[pointer](cgRelBare), cast[pointer](cgRelAsked), cast[pointer](cgPositionIn), cast[pointer](cgInChoices), cast[pointer](cgInType), cast[pointer](cgInSystem), cast[pointer](cgInDescribedAs),
    cast[pointer](cgSqrt), cast[pointer](cgIndex), cast[pointer](cgAbs),
    cast[pointer](cgCardOverride), cast[pointer](cgCard), cast[pointer](cgMatrix),
    cast[pointer](cgIdentity), cast[pointer](cgNormLabel), cast[pointer](cgNorm),
    cast[pointer](cgInnerCount), cast[pointer](cgInner), cast[pointer](cgTranspose),
    cast[pointer](cgUnsupported), cast[pointer](cgMerge), cast[pointer](cgCall),
    cast[pointer](cgIterated), cast[pointer](cgBigLogic), cast[pointer](cgBigFold),
    cast[pointer](cgAccess), cast[pointer](cgBrace), cast[pointer](cgBold),
    cast[pointer](cgGraphSet), cast[pointer](cgLimit), cast[pointer](cgBin),
    cast[pointer](cgNeg), cast[pointer](cgTruth), cast[pointer](cgNot), cast[pointer](cgLogic),
    cast[pointer](cgBool), cast[pointer](cgFrac), cast[pointer](cgRoot),
    cast[pointer](cgRound), cast[pointer](cgFact), cast[pointer](cgBinom),
    cast[pointer](cgTuple), cast[pointer](cgListView), cast[pointer](cgOperands),
    cast[pointer](codeNum), cast[pointer](codeSym), cast[pointer](codeStyled),
    cast[pointer](codeStr), cast[pointer](codeCall), cast[pointer](codeIterated),
    cast[pointer](codeBigLogic), cast[pointer](codeBigFold), cast[pointer](codeAccess),
    cast[pointer](codeBrace), cast[pointer](codeBold), cast[pointer](codeGraphSet),
    cast[pointer](codeLimit), cast[pointer](codeIntegral), cast[pointer](cgIntegral),
    cast[pointer](codePath), cast[pointer](cgPath),
    cast[pointer](codeNabla), cast[pointer](cgNabla),
    cast[pointer](codeWhen), cast[pointer](cgWhen), cast[pointer](codeFallback),
    cast[pointer](cgFallback), cast[pointer](cgTupleMaybe),
    cast[pointer](codeUnsupported), cast[pointer](codeMerge)]

proc harvest(j: JsonNode; roots: var seq[Node]) =
  if j.isNil: return
  case j.kind
  of JObject:
    if j.hasKey("_type"):
      try:
        let n = conv(j)
        if n != nil: roots.add n
      except Exception:
        discard
    for _, v in j.pairs: harvest(v, roots)
  of JArray:
    for v in j.elems: harvest(v, roots)
  else: discard

proc programNodes*(prog: Program): seq[Node] =
  var seen = initHashSet[pointer]()
  var nodes: seq[Node]
  var stack: seq[Node]
  proc visit(root: Node) =
    stack.setLen(0)
    stack.add root
    while stack.len > 0:
      let n = stack.pop()
      if n.isNil: continue
      let key = cast[pointer](n)
      if key in seen: continue
      seen.incl key
      nodes.add n
      let cs = kidsOf(n)
      for k in countdown(cs.len - 1, 0): stack.add cs[k]
  for st in prog.stmts:
    case st.kind
    of sVar: visit(st.body)
    of sFunc: visit(st.fnBody)
    of sOutput:
      for e in st.exprs: visit(e)
    else: discard
  convMemo = true
  var roots: seq[Node]
  for st in prog.stmts:
    case st.kind
    of sDescribe: harvest(st.describe, roots)
    of sSystem: harvest(st.sysJson, roots)
    else: discard
  for r in roots: visit(r)
  nodes

proc shapeHash*(nodes: seq[Node]): uint64 =
  result = 14695981039346656037'u64
  template mix(s: string) =
    for ch in s:
      result = (result xor uint64(ord(ch))) * 1099511628211'u64
    result = (result xor 0xff'u64) * 1099511628211'u64
  mix($nodes.len)
  for n in nodes:
    mix($ord(n.kind))
    let cs = kidsOf(n)
    var present = ""
    for c in cs: present.add(if c.isNil: '0' else: '1')
    mix(present)
    mix(if n.inParens: "p" else: "")
    case n.kind
    of nNum: mix($n.decimal & $n.ivalOk & $n.ival & $cast[uint64](n.num) & n.bigText)
    of nSym: mix(n.sym)
    of nStyled: mix(n.style & "{" & n.sname & "}")
    of nStr: mix(n.str & $n.isText)
    of nBin: mix($ord(n.bop) & n.bopText & (if n.beside: "b" else: ""))
    of nRel: mix($ord(n.rop) & n.ropText)
    of nLogic: mix($ord(n.lop))
    of nCall: mix(n.fname)
    of nSum, nProd, nBigLogic, nBigFold: mix(n.iterVar)
    of nFloor, nCeil, nRound: mix($n.asInt)
    of nMatrix: mix($n.rowLens)
    of nUnsupported: mix(n.what)
    of nIntegral: mix(n.intVar & $n.intForm & n.intVars.join("\x1f") & "\x1e" & n.intDiffs.join("\x1f") &
                      "\x1e" & $n.intBox & "\x1e" & n.intMethod)
    else: discard

var programCodes: seq[NodeCode]

proc readMarks(nodes: seq[Node]; marks: seq[int]; terms: bool; outMarked: var seq[bool]) =
  var k = 0
  while k < marks.len:
    let id = marks[k]
    let fine = marks[k + 1] == 1
    k += 2
    if id < 0:
      outMarked[-1 - id] = true
      continue
    let n = nodes[id]
    if terms:
      if n.kind notin {nSum, nProd, nBigLogic, nBigFold, nBrace, nBold}:
        stderr.writeLine "internal: node " & $id & " is marked for its terms, but it is a " & $n.kind
        quit(2)
      n.parTerms = true
      n.parFine = fine
    else:
      n.parOperands = true

proc runCompiled*(programJson: string; codes: sink seq[NodeCode]; shape: uint64;
                  order, waits: seq[int]; alone: seq[bool];
                  terms, operands: seq[int]) =
  programCodes = codes
  setFloatMode()
  let bad = floatModeCheck()
  if bad.len > 0:
    stderr.writeLine "precision self-test failed: " & bad
    quit(2)
  if paramCount() > 0:
    echo "The program takes no arguments: it is run as it was compiled (" & paramStr(1) & " given)."
    quit(2)
  programDir = getAppDir()
  let js = parseJson(programJson)
  let prog = toProgram(js)
  let nodes = programNodes(prog)
  if nodes.len != programCodes.len or shapeHash(nodes) != shape:
    stderr.writeLine "internal: the program's nodes are not the ones compiled"
    quit(2)
  for i, n in nodes: n.code = cast[pointer](programCodes[i])
  var outMarked = newSeq[bool](prog.stmts.len)
  readMarks(nodes, terms, true, outMarked)
  readMarks(nodes, operands, false, outMarked)
  convFrozen = true
  compiledMode = true
  reportCodeless = existsEnv("RQSL_CODELESS")
  reportParallel = existsEnv("RQSL_PARALLEL")
  var res: RunResult
  try:
    var plan: StmtPlan
    plan.outputs = outMarked
    var k = 0
    plan.alone = alone
    for i in 0 ..< prog.stmts.len:
      let c = waits[k]
      plan.waits.add waits[k + 1 .. k + c]
      k += c + 1
    res = run(prog, order, plan)
  except Unsupported as e:
    echo "Evaluation error: " & cannotUseText(e)
    quit(1)
  let mode = floatModeProblem()
  if mode.len > 0:
    stderr.writeLine "the processor's floating-point mode changed while running: " & mode
    quit(2)
  if res.error.len > 0:
    echo "Evaluation error: " & res.error
    quit(1)
  for k, o in res.outputs:
    echo outputHeading(prog, k)
    echo o
  stopPool()
