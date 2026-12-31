import std/[strutils, tables, sets]
import ../rt/[ir, eval]
import effects

const perModule* = 1500

type
  Gen = object
    ids: Table[pointer, int]
    module: seq[int]
    nodes: seq[Node]
    split: HashSet[int]

proc lit(s: string): string =
  result = "\""
  for ch in s:
    case ch
    of '"': result.add "\\\""
    of '\\': result.add "\\\\"
    of ' ' .. '!', '#' .. '[', ']' .. '~': result.add ch
    else: result.add "\\x" & toHex(ord(ch), 2)
  result.add "\""

proc codeName(g: Gen; i: int): string =
  let sh = sharedCode(g.nodes[i].kind)
  if sh.len > 0: sh else: "c" & $i

proc operandOf(g: Gen; self: int; path: string; k: Node; uses: var HashSet[int]): string =
  if k.isNil: return "rt.eval(" & path & ", sc)"
  let j = g.ids[cast[pointer](k)]
  let m = g.module[j]
  if m == -1 or m == g.module[self]: return "cgEv(rt, " & path & ", sc, " & g.codeName(j) & ")"
  if m > g.module[self]:
    uses.incl m
    return "cgEv(rt, " & path & ", sc, " & g.codeName(j) & ")"
  "rt.eval(" & path & ", sc)"

proc body(g: Gen; self: int; uses: var HashSet[int]): seq[string] =
  let n = g.nodes[self]
  template operand(path: string; k: Node): string = operandOf(g, self, path, k, uses)
  let plainRel = n.kind != nRel or not (
    chained(n) or n.rop in {roIn, roNotIn})
  var maybeTuple = false
  if n.kind == nTuple:
    for k in n.kids:
      let u = unparen(k)
      if u != nil and u.kind in {nWhen, nFallback}: maybeTuple = true
  let split = self in g.split and plainRel and not maybeTuple and
              n.kind in {nBin, nRel, nLogic, nFrac, nRoot, nBinom, nTuple, nMatrix, nInner}
  template E(i: int): string =
    (if split: "vs[" & $i & "]" else: operand("n.kids[" & $i & "]", n.kids[i]))
  template ret(x: string): string = "return cgPost(n, " & x & ")"
  var s: seq[string]
  if split: s.add "let vs = cgOperands(rt, n, sc)"
  case n.kind
  of nBin:
    let op = "BinOp(" & $ord(n.bop) & ")"
    if n.bop == boMul:
      if isBareIdentity(n.kids[0]):
        s.add "let r = " & E(1)
        if n.beside: s.add "cgNotBeside(r)"
        s.add ret("cgBin(" & op & ", " & lit(n.bopText) & ", cgIdentityFor(r, true), r)")
        return s
      if isBareIdentity(n.kids[1]):
        s.add "let l = " & E(0)
        if n.beside: s.add "cgNotBeside(l)"
        s.add ret("cgBin(" & op & ", " & lit(n.bopText) & ", l, cgIdentityFor(l, false))")
        return s
    s.add "let l = " & E(0)
    s.add "let r = " & E(1)
    if n.beside:
      s.add "cgNotBeside(l)"
      s.add "cgNotBeside(r)"
    s.add ret("cgBin(" & op & ", " & lit(n.bopText) & ", l, r)")
  of nRel:
    if n.descJ != nil:
      s.add ret("rt.describedAsIn(n, sc)")
      return s
    let op = "RelOp(" & $ord(n.rop) & ")"
    let (ln, rn) = (n.kids[0], n.kids[1])
    let relate = if n.inBrackets: "cgRelAsked" else: "cgRelBare"
    if chained(n):
      s.add "let t0 = " & E(0)
      var at = n
      var path = "n"
      var i = 0
      while true:
        let last = not chained(at)
        path.add ".kids[1]"
        let term = "t" & $(i + 1)
        s.add "let " & term & " = " &
          (if last: operand(path, at.kids[1]) else: operand(path & ".kids[0]", at.kids[1].kids[0]))
        let holds = relate & "(rt, RelOp(" & $ord(at.rop) & "), t" & $i & ", " & term & ")"
        if last:
          s.add ret(holds)
          return s
        s.add "if not cgTruth(" & holds & "): " & ret("cgBool(false)")
        at = at.kids[1]
        inc i
    if n.rop in {roIn, roNotIn}:
      let choices = unparen(rn)
      if choices != nil and choices.kind in {nLogic, nNot} and not choices.bracketed:
        s.add ret("cgInChoices(rt, n, sc)")
        return s
      if barePosition(ln):
        s.add ret("cgPositionIn(rt, n, " & E(0) & ", " & E(1) & ")")
        return s
      let setSide = unparen(rn)
      if setSide != nil and setSide.kind == nStr and setSide.str == "Originator" and
         not setSide.isText:
        s.add ret("cgInDescribedAs(rt, " & E(0) & ", " & lit(setSide.str) & ", " & $(n.rop != roIn) & ")")
        return s
      if setSide != nil and setSide.kind == nStr and setSide.str in ["System", "system"] and
         not setSide.isText:
        s.add ret("cgInSystem(rt, " & lit(systemNameOf(ln)) & ", " & $(n.rop != roIn) &
                  ", proc (): Value = " & E(0) & ")")
        return s
      if setSide != nil and setSide.kind == nStr:
        s.add ret("cgInType(rt, " & E(0) & ", " & lit(setSide.str) & ", " & $setSide.isText & ", " &
                  $(n.rop != roIn) & ", " & $n.inBrackets & ")")
        return s
    s.add "let l = " & E(0)
    s.add "let r = " & E(1)
    s.add ret(relate & "(rt, " & op & ", l, r)")
  of nLogic:
    s.add "let a = " & E(0)
    s.add "let b = " & E(1)
    s.add ret("cgLogic(LogicOp(" & $ord(n.lop) & "), a, b)")
  of nNot: s.add ret("cgNot(" & E(0) & ")")
  of nNeg: s.add ret("cgNeg(" & E(0) & ")")
  of nFrac:
    s.add "let a = " & E(0)
    s.add "let b = " & E(1)
    s.add ret("cgFrac(a, b)")
  of nSqrt: s.add ret("cgSqrt(" & E(0) & ")")
  of nRoot:
    s.add "let a = " & E(0)
    s.add "let b = " & E(1)
    s.add ret("cgRoot(a, b)")
  of nIndex:
    s.add "let base = cgListView(" & E(0) & ")"
    s.add "let idx = " & E(1)
    s.add ret("cgIndex(base, idx)")
  of nAbs: s.add ret("cgAbs(" & E(0) & ")")
  of nFloor, nCeil, nRound:
    s.add ret("cgRound(NodeKind(" & $ord(n.kind) & "), " & E(0) & ", " & $n.asInt & ")")
  of nFact: s.add ret("cgFact(" & E(0) & ")")
  of nBinom:
    s.add "let a = " & E(0)
    s.add "let b = " & E(1)
    s.add ret("cgBinom(a, b)")
  of nCases:
    for p in 0 ..< n.kids.len div 2:
      s.add "if cgTruth(" & E(2 * p + 1) & "): " & ret(E(2 * p))
    s.add ret(E(n.kids.high))
  of nTuple:
    if n.inPlaceTemplate:
      s.add ret("rt.inPlaceTemplate(n, sc)")
    elif maybeTuple:
      s.add ret("cgTupleMaybe(rt, n, sc)")
    elif n.kids.len == 0:
      s.add ret("cgTuple(newSeq[Value]())")
    else:
      s.add "var xs = newSeqOfCap[Value](" & $n.kids.len & ")"
      for i in 0 ..< n.kids.len: s.add "xs.add " & E(i)
      s.add ret("cgTuple(xs)")
  of nParens: s.add ret(E(0))
  of nCharLen: s.add ret("rt.charLen(n, sc)")
  of nCard:
    s.add "let o = cgCardOverride(n, sc)"
    s.add "if o != nil: " & ret("o")
    s.add ret("cgCard(" & E(0) & ")")
  of nMatrix:
    s.add "var rows = newSeqOfCap[seq[Value]](" & $n.rowLens.len & ")"
    var k = 0
    for len in n.rowLens:
      s.add "block:"
      s.add "  var row = newSeqOfCap[Value](" & $len & ")"
      for _ in 0 ..< len:
        s.add "  row.add " & E(k)
        inc k
      s.add "  rows.add row"
    s.add ret("cgMatrix(rows)")
  of nIdentity: s.add ret("cgIdentity(" & E(0) & ")")
  of nNorm:
    let o = n.kids[1]
    let label = cgNormLabel(n)
    s.add "let v = " & E(0)
    let order = if o != nil and label.len == 0: E(1) else: "nil"
    s.add ret("cgNorm(v, " & lit(label) & ", " & order & ")")
  of nInner:
    if n.kids.len != 2:
      s.add "cgInnerCount(n)"
    else:
      s.add "let a = " & E(0)
      s.add "let b = " & E(1)
      s.add ret("cgInner(a, b)")
  of nTranspose: s.add ret("cgTranspose(" & E(0) & ")")
  else:
    raise newException(Defect, "codegen: no proc of its own for a " & $n.kind)
  s

type
  Module* = tuple[name, text: string]

proc generate*(nodes: seq[Node]; order: seq[int]; plan: Plan; jsonFile, name: string;
               shapeHash: uint64): seq[Module] =
  var g = Gen(nodes: nodes)
  for m in plan.operands:
    if m.node >= 0: g.split.incl m.node
  g.module = newSeq[int](nodes.len)
  var own: seq[int]
  for i, n in nodes:
    g.ids[cast[pointer](n)] = i
    if sharedCode(n.kind).len > 0:
      g.module[i] = -1
    else:
      g.module[i] = own.len div perModule
      own.add i
  let nMods = (own.len + perModule - 1) div perModule
  for m in 0 ..< nMods:
    var uses = initHashSet[int]()
    var procs = newStringOfCap(perModule * 600)
    var decls = ""
    for k in m * perModule ..< min((m + 1) * perModule, own.len):
      let i = own[k]
      decls.add "proc c" & $i & "*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.}\n"
      procs.add "# " & $i & ": " & $nodes[i].kind & "\n"
      procs.add "proc c" & $i & "*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =\n"
      for st in g.body(i, uses): procs.add "  " & st & "\n"
    var t = "# generated by rqsl: the code of a program's nodes (do not edit)\n"
    t.add "import rt/[ir, eval, values]\n"
    for u in uses: t.add "import " & name & "_m" & $u & "\n"
    t.add "\n" & decls & "\n" & procs
    result.add((name & "_m" & $m, t))
  var t = "# generated by rqsl: a program (do not edit)\n"
  t.add "import rt/[ir, eval, values, compiled]\n"
  for m in 0 ..< nMods: t.add "import " & name & "_m" & $m & "\n"
  t.add "\nconst programJson = staticRead(" & lit(jsonFile) & ")\n\n"
  t.add "proc run_" & name & "*() =\n"
  var codes: seq[string]
  for i in 0 ..< nodes.len:
    codes.add(if i == 0: "NodeCode(" & g.codeName(0) & ")" else: g.codeName(i))
  var lines: seq[string]
  var cur = ""
  for k, c in codes:
    if cur.len > 90:
      lines.add cur
      cur = ""
    cur.add c & (if k < codes.len - 1: ", " else: "")
  if cur.len > 0: lines.add cur
  t.add "  let codes: seq[NodeCode] = " &
        (if codes.len == 0: "@[]" else: "@[\n    " & lines.join("\n    ") & "]") & "\n"
  var ord: seq[string]
  for k in order: ord.add $k
  t.add "  let order: seq[int] = @[" & ord.join(", ") & "]\n"
  var w: seq[string]
  for ws in plan.waits:
    w.add $ws.len
    for j in ws: w.add $j
  var al: seq[string]
  for b in plan.alone: al.add(if b: "true" else: "false")
  t.add "  let waits: seq[int] = @[" & w.join(", ") & "]\n"
  t.add "  let alone: seq[bool] = @[" & al.join(", ") & "]\n"
  proc flat(ms: seq[Mark]): string =
    var xs: seq[string]
    for m in ms:
      xs.add $m.node
      xs.add(if m.fine: "1" else: "0")
    xs.join(", ")
  let terms = flat(plan.terms)
  let operands = flat(plan.operands)
  t.add "  let terms: seq[int] = @[" & terms & "]\n"
  t.add "  let operands: seq[int] = @[" & operands & "]\n"
  t.add "  runCompiled(programJson, codes, " & $shapeHash &
        "'u64, order, waits, alone, terms, operands)\n"
  result.add((name, t))
