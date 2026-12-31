import std/[sets, tables, json, strutils]
import ../rt/[ir, eval, fromjson, program]

type
  Res* = enum
    rRandom
    rCalls
  Eff* = object
    unknown*: bool
    match*: bool
    stmtCtx*: bool
    sysCall*: bool
    res*: set[Res]
  Mark* = object
    node*: int
    fine*: bool
  Plan* = object
    waits*: seq[seq[int]]
    alone*: seq[bool]
    terms*: seq[Mark]
    operands*: seq[Mark]
    why*: seq[string]

const matchingNames = ["\\operatorname{scan}", "\\operatorname{revscan}", "\\operatorname{translate}",
                       "\\operatorname{eval}", "\\operatorname{evalrec}", "\\operatorname{check}"]
const placeholderStyles = ["small", "underparen", "underbrack", "overbrack", "underbrace"]
const heavy = 300

proc `+=`(a: var Eff; b: Eff) =
  a.unknown = a.unknown or b.unknown
  a.match = a.match or b.match
  a.stmtCtx = a.stmtCtx or b.stmtCtx
  a.sysCall = a.sysCall or b.sysCall
  a.res = a.res + b.res

proc available*(e: Eff): bool =
  not (e.unknown or e.match or e.stmtCtx or e.sysCall) and e.res == {}

type
  MarkAt = object
    ok: bool
    fine: bool
  Analysis = object
    funcs: Table[string, Stmt]
    defs: Table[string, Node]
    systems: Table[string, JsonNode]
    memo: Table[string, Eff]
    busy: HashSet[string]
    costs: Table[string, int]
    terms, operands: Table[pointer, MarkAt]

proc nodeEff(a: var Analysis; n: Node; bound: HashSet[string]): Eff

proc iterNamesOf(v: string): seq[string] =
  @[v, "\\small{" & v & "}", "\\underparen{" & v & "}", "\\underbrack{" & v & "}",
    "\\overbrack{" & v & "}", "\\doublebox{" & v & "}"]

proc summary(a: var Analysis; key: string; body: Node; bound: HashSet[string]): Eff =
  if key in a.memo: return a.memo[key]
  if key in a.busy:
    return Eff(unknown: true)
  a.busy.incl key
  result = a.nodeEff(body, bound)
  if key[0] == 'f':
    result.stmtCtx = false
    result.sysCall = false
  a.busy.excl key
  a.memo[key] = result

proc nameEff(name: string; styled: bool; style: string; bound: HashSet[string]): Eff =
  if name in bound: return
  if styled and style in placeholderStyles:
    return Eff(stmtCtx: true)
  if not styled and name.startsWith("idx") and
     (name.len == 3 or name[3 .. ^1].allCharsInSet({'0'..'9'})):
    return Eff(stmtCtx: true)

proc systemEff(a: var Analysis; name: string): Eff =
  let key = "s " & name
  if key in a.memo: return a.memo[key]
  var e = Eff(sysCall: true)
  var stack = @[a.systems[name]]
  while stack.len > 0:
    let j = stack.pop()
    if j.isNil: continue
    case j.kind
    of JObject:
      if j.hasKey("_type"):
        let n = try: conv(j) except CatchableError: nil
        if n != nil: e += a.nodeEff(n, initHashSet[string]())
      else:
        for _, v in j.pairs: stack.add v
    of JArray:
      for v in j.elems: stack.add v
    else: discard
  a.memo[key] = e
  e

proc namesIn(n: Node; acc: var HashSet[string]) =
  if n.isNil: return
  case n.kind
  of nSym: acc.incl n.sym
  of nStyled: acc.incl "\\" & n.style & "{" & n.sname & "}"
  else: discard
  for c in kidsOf(n): namesIn(c, acc)

proc costOf(a: var Analysis; n: Node): int =
  if n.isNil: return 0
  result = 1
  case n.kind
  of nSum, nProd, nBigLogic, nBigFold: result = 1000
  of nLimit, nIntegral, nGraphSet: result = 1000
  of nAccess, nBrace, nBold: result = 200
  of nCall:
    if n.fname in a.systems or n.fname in matchingNames: return 10000
    if n.fname in a.funcs:
      if n.fname notin a.costs:
        a.costs[n.fname] = 0
        a.costs[n.fname] = a.costOf(a.funcs[n.fname].fnBody)
      result = 20 + a.costs[n.fname]
    else: result = 5
  else: discard
  for c in kidsOf(n): result += a.costOf(c)
  result = min(result, 1_000_000)

proc noteMark(t: var Table[pointer, MarkAt]; n: Node; e: Eff; fine = false) =
  let key = cast[pointer](n)
  var m = t.getOrDefault(key, MarkAt(ok: true, fine: fine))
  m.ok = m.ok and available(e)
  t[key] = m

const operandKinds = {nBin, nRel, nLogic, nFrac, nRoot, nBinom, nTuple, nMatrix, nInner, nCall}

proc nodeEff(a: var Analysis; n: Node; bound: HashSet[string]): Eff =
  if n.isNil: return
  case n.kind
  of nNum, nStr, nUnsupported, nMerge: discard
  of nSym: result = nameEff(n.sym, false, "", bound)
  of nStyled:
    result = nameEff("\\" & n.style & "{" & n.sname & "}", true, n.style, bound)
  of nCall:
    var heavyKids = 0
    var kidsEff: Eff
    for c in n.kids:
      kidsEff += a.nodeEff(c, bound)
      if a.costOf(c) >= heavy: inc heavyKids
    result += kidsEff
    result += a.nodeEff(n.power, bound)
    result += a.nodeEff(n.base, bound)
    result += a.nodeEff(n.times, bound)
    let name = n.fname
    if name.startsWith(overListsMark):
      let f = name[overListsMark.len .. ^1]
      var each: Eff
      if f in a.funcs:
        let fs = a.funcs[f]
        each = a.summary("f " & f, fs.fnBody, fs.params.toHashSet)
      elif f in a.systems or f in sampleNames or f.startsWith(usedWithMark) or
           f.len > 0 and f[^1] == '\'':
        each.unknown = true
      result += each
      each.match = false
      each.res = {}
      a.operands.noteMark(n, each)
      return
    if name in a.systems:
      result += a.systemEff(name)
    elif name.len > 0 and name[^1] == '\'':
      var base = name
      while base.len > 0 and base[^1] == '\'': base.setLen(base.len - 1)
      if base in a.funcs:
        let f = a.funcs[base]
        result += a.summary("f " & base, f.fnBody, f.params.toHashSet)
    elif name in matchingNames:
      result.match = true
    elif name in sampleNames:
      result.res.incl rRandom
    elif name.startsWith(usedWithMark):
      result.res.incl rCalls
    elif name in a.funcs:
      let f = a.funcs[name]
      result += a.summary("f " & name, f.fnBody, f.params.toHashSet)
      if name in watchedFuncs: result.res.incl rCalls
    if heavyKids >= 2 and name notin a.systems and name notin matchingNames and
       not (name.len > 0 and name[^1] == '\''):
      a.operands.noteMark(n, kidsEff)
  of nLimit, nIntegral:
    for c in kidsOf(n): result += a.nodeEff(c, bound)
    var names = initHashSet[string]()
    namesIn(n, names)
    var seen = initHashSet[string]()
    var todo: seq[string]
    for nm in names: todo.add nm
    while todo.len > 0:
      let nm = todo.pop()
      if nm in seen or nm notin a.defs: continue
      seen.incl nm
      result += a.summary("d " & nm, a.defs[nm], initHashSet[string]())
      var more = initHashSet[string]()
      namesIn(a.defs[nm], more)
      for m in more: todo.add m
  of nSum, nProd, nBigLogic, nBigFold:
    var inner = bound
    for nm in iterNamesOf(n.iterVar): inner.incl nm
    for k in 0 ..< n.kids.len:
      let e = a.nodeEff(n.kids[k], if k == n.kids.len - 1: inner else: bound)
      if k == n.kids.len - 1 and n.kids[k] != nil:
        a.terms.noteMark(n, e, a.costOf(n.kids[k]) >= heavy)
      result += e
  of nAccess, nBrace, nBold:
    result.stmtCtx = true
    for c in kidsOf(n): result += a.nodeEff(c, bound)
    if n.kind == nBrace:
      var rows: Eff
      for c in n.slots: rows += a.nodeEff(c, bound)
      for c in n.given: rows += a.nodeEff(c, bound)
      rows.stmtCtx = false
      var cost = 0
      for c in n.slots: cost += a.costOf(c)
      a.terms.noteMark(n, rows, cost >= heavy)
    elif n.kind == nBold:
      var combos = a.nodeEff(n.kids[0], bound)
      combos.stmtCtx = false
      a.terms.noteMark(n, combos, a.costOf(n.kids[0]) >= heavy)
  of nGraphSet:
    result.stmtCtx = true
    for c in kidsOf(n): result += a.nodeEff(c, bound)
  else:
    var heavyKids = 0
    for c in kidsOf(n):
      result += a.nodeEff(c, bound)
      if n.kind in operandKinds and a.costOf(c) >= heavy: inc heavyKids
    if heavyKids >= 2: a.operands.noteMark(n, result)

proc definedNames(st: Stmt): seq[string] =
  case st.kind
  of sVar: @[st.name]
  of sFunc: @[st.fnName]
  of sTokens: st.tokenNames
  of sDescribe: @[st.describe{"name"}.getStr]
  of sSystem: @[st.sysName]
  of sData: (if st.dataOp.startsWith("read_"): fileNames(st.dataOp, st.dataFile) else: @[])
  else: @[]

proc marksOf(t: Table[pointer, MarkAt]; nodes: seq[Node]): seq[Mark] =
  for k, node in nodes:
    let m = t.getOrDefault(cast[pointer](node), MarkAt(ok: false))
    if m.ok:
      result.add Mark(node: k, fine: m.fine)

proc plan*(prog: Program; order: seq[int]; nodes: seq[Node]): Plan =
  var a = Analysis()
  for st in prog.stmts:
    case st.kind
    of sFunc: a.funcs[st.fnName] = st
    of sVar:
      if not st.isTemplate and st.body != nil: a.defs[st.name] = st.body
    of sSystem: a.systems[st.sysName] = st.sysJson
    else: discard
  let n = prog.stmts.len
  var effs = newSeq[Eff](n)
  var makers = initTable[string, int]()
  for st in prog.stmts:
    for nm in definedNames(st):
      makers[nm] = makers.getOrDefault(nm, 0) + 1
  result.waits = newSeq[seq[int]](n)
  result.alone = newSeq[bool](n)
  result.why = newSeq[string](n)
  for i, st in prog.stmts:
    for j in prog.graph[i]: result.waits[i].add j
    var why = ""
    case st.kind
    of sVar:
      effs[i] = a.nodeEff(st.body, initHashSet[string]())
    of sOutput:
      var heavyOuts = 0
      for e in st.exprs:
        effs[i] += a.nodeEff(e, initHashSet[string]())
        if a.costOf(e) >= heavy: inc heavyOuts
      if heavyOuts >= 2 and available(effs[i]):
        result.operands.add Mark(node: -1 - i)
    of sFunc: discard
    of sDescribe: why = "a description"
    of sTokens: why = "a token list"
    of sSystem: why = "a system"
    of sData: why = (if st.dataOp.startsWith("read_"): "a file read" else: "a file written")
    for nm in definedNames(st):
      if makers.getOrDefault(nm, 0) > 1 and why.len == 0: why = nm & " is made by more than one statement"
    if why.len == 0:
      if effs[i].unknown: why = "something the analysis does not place"
      elif effs[i].match: why = "template matching"
    result.alone[i] = why.len > 0
    result.why[i] = if why.len > 0: "alone: " & why
                    else: "with others" & (if effs[i].res != {}: " (in turn: " & $effs[i].res & ")" else: "")
  for r in Res:
    var last = -1
    for i in order:
      if r in effs[i].res:
        if last >= 0 and last notin result.waits[i]: result.waits[i].add last
        last = i
  result.terms = marksOf(a.terms, nodes)
  result.operands.add marksOf(a.operands, nodes)
