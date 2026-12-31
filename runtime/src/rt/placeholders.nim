type
  Asg = seq[tuple[name: string, pos: int]]
  Pend = object
    cons: Node
    stepName: string
    fresh: seq[string]
    range: int
  OnEach = proc (a: Asg; reached: seq[Value]; pend: seq[Pend])
  RunFrame = object
    ai, si: int
    curs: seq[Value]
    got: seq[Value]

const phStyles = [("small", "idx"), ("underparen", "node"), ("underbrack", "edge"),
                  ("overbrack", "weight"), ("underbrace", "spawn")]

proc famOfStyle(style: string): string =
  for (s, f) in phStyles:
    if s == style: return f
  ""

proc isFamWord(nm, fam: string): bool =
  if not nm.startsWith(fam): return false
  for c in nm[fam.len .. ^1]:
    if c notin {'0'..'9'}: return false
  true

proc isPlaceholderStyled*(style, name: string): bool =
  let f = famOfStyle(style)
  f.len > 0 and isFamWord(name, f)

proc lookupAsg(a: Asg; name: string): int =
  for (n, p) in a:
    if n == name: return p
  0

proc definePh(sc: Scope; name: string; pos: int) =
  let v = newInt(int64(pos))
  sc.define(name, v)
  for (s, _) in phStyles: sc.define("\\" & s & "{" & name & "}", v)

proc phScope(sc: Scope): Scope =
  result = newScope(sc)
  result.phIter = true

proc rowScope(sc: Scope; asg: Asg; step: int): Scope =
  result = phScope(sc)
  result.rowStep = step
  for (n, p) in asg: definePh(result, n, p)

proc linkedStep(sc: Scope): int =
  var s = sc
  while s != nil:
    if s.phIter: return s.rowStep
    s = s.parent
  0

proc boundAsg(sc: Scope; names: seq[string]; ownClock = true): Asg =
  for nm in names:
    var s = sc
    var found = false
    var linked = true
    while s != nil and not found:
      var look = true
      if ownClock and s.phIter:
        if s.rowStep == 0: linked = false
        look = linked
      if look:
        for key in [nm, "\\small{" & nm & "}", "\\underparen{" & nm & "}",
                    "\\underbrack{" & nm & "}", "\\overbrack{" & nm & "}"]:
          let v = s.vars.getOrDefault(key)
          if v != nil and v.kind in {vkInt, vkFloat}:
            result.add((name: nm, pos: int(v.toInt)))
            found = true
            break
      s = s.parent

proc rowFixedNames(sc: Scope): seq[string] =
  var s = sc
  while s != nil:
    if s.phIter:
      if s.rowStep == 0: return
      for key, v in s.vars:
        if v != nil and not key.startsWith("\\") and key notin result: result.add key
    s = s.parent

proc phNamesInto(n: Node; acc: var seq[string]) =
  if n.isNil: return
  template add(nm: string) =
    if nm notin acc: acc.add nm
  case n.kind
  of nStyled:
    if isPlaceholderStyled(n.style, n.sname): add(n.sname)
  of nSym:
    if isFamWord(n.sym, "idx"): add(n.sym)
  of nAccess:
    for st in n.steps:
      if st.name.len > 0: add(st.name)
      if st.pos != nil: phNamesInto(st.pos, acc)
      if st.cons != nil: phNamesInto(st.cons, acc)
  of nBrace, nBold: discard
  of nGraphSet:
    for k in n.kids: phNamesInto(k, acc)
  of nCall:
    for k in n.kids: phNamesInto(k, acc)
    phNamesInto(n.power, acc)
    phNamesInto(n.base, acc)
    phNamesInto(n.times, acc)
  else:
    for k in n.kids: phNamesInto(k, acc)

proc phNames(n: Node): seq[string] = phNamesInto(n, result)

proc allNamesInto(n: Node; acc: var seq[string]) =
  if n.isNil: return
  case n.kind
  of nStyled:
    if isPlaceholderStyled(n.style, n.sname) and n.sname notin acc: acc.add n.sname
  of nSym:
    if isFamWord(n.sym, "idx") and n.sym notin acc: acc.add n.sym
  of nAccess:
    for st in n.steps:
      if st.name.len > 0 and st.name notin acc: acc.add st.name
      allNamesInto(st.pos, acc)
      allNamesInto(st.cons, acc)
    for k in n.kids: allNamesInto(k, acc)
  of nBrace:
    for k in n.slots: allNamesInto(k, acc)
    for k in n.given: allNamesInto(k, acc)
  of nCall:
    for k in n.kids: allNamesInto(k, acc)
    allNamesInto(n.power, acc)
    allNamesInto(n.base, acc)
    allNamesInto(n.times, acc)
  else:
    for k in n.kids: allNamesInto(k, acc)

proc unsupportedIn(n: Node): string =
  if n.isNil: return ""
  if n.kind == nUnsupported: return n.what
  if n.kind == nCall:
    for x in [n.power, n.base, n.times]:
      let w = unsupportedIn(x)
      if w.len > 0: return w
  if n.kind == nAccess:
    for st in n.steps:
      for x in [st.pos, st.cons]:
        let w = unsupportedIn(x)
        if w.len > 0: return w
  for k in n.kids:
    let w = unsupportedIn(k)
    if w.len > 0: return w
  ""

proc namedSteps(a: Node): seq[string] =
  for st in a.steps:
    if st.name.len > 0 and st.name notin result: result.add st.name

proc hasNamedStep(a: Node): bool =
  for st in a.steps:
    if st.name.len > 0: return true
  false

proc collectAccesses(n: Node; acc: var seq[Node]) =
  if n.isNil: return
  case n.kind
  of nAccess:
    if n.hasNamedStep:
      acc.add n
      return
    for k in n.kids: collectAccesses(k, acc)
    for st in n.steps:
      collectAccesses(st.pos, acc)
      collectAccesses(st.cons, acc)
  of nBrace, nBold: discard
  of nGraphSet:
    for k in n.kids: collectAccesses(k, acc)
  of nCall:
    for k in n.kids: collectAccesses(k, acc)
    collectAccesses(n.power, acc)
    collectAccesses(n.base, acc)
    collectAccesses(n.times, acc)
  else:
    for k in n.kids: collectAccesses(k, acc)

proc accessesOf(n: Node): seq[Node] = collectAccesses(n, result)

proc allAccessesInto(n: Node; acc: var seq[Node]; shared = false) =
  if n.isNil: return
  if shared and eachTermAlone(n):
    for k in n.kids[0 ..< ^1]: allAccessesInto(k, acc, shared)
    return
  if n.kind == nAccess and n.hasNamedStep: acc.add n
  case n.kind
  of nBrace:
    for k in n.slots: allAccessesInto(k, acc, shared)
    for k in n.given: allAccessesInto(k, acc, shared)
  of nAccess:
    for k in n.kids: allAccessesInto(k, acc, shared)
    for st in n.steps:
      allAccessesInto(st.pos, acc, shared)
      allAccessesInto(st.cons, acc, shared)
  of nCall:
    for k in n.kids: allAccessesInto(k, acc, shared)
    allAccessesInto(n.power, acc, shared)
    allAccessesInto(n.base, acc, shared)
    allAccessesInto(n.times, acc, shared)
  else:
    for k in n.kids: allAccessesInto(k, acc, shared)

proc linkedBracesInto(n: Node; acc, own: var seq[Node]; shared = false) =
  if n.isNil: return
  if shared and eachTermAlone(n):
    for k in n.kids[0 ..< ^1]: linkedBracesInto(k, acc, own, shared)
    return
  case n.kind
  of nBrace: acc.add n
  of nBold: own.add n
  of nGraphSet:
    for k in n.kids: linkedBracesInto(k, acc, own, shared)
  of nAccess:
    own.add n.kids[0]
    for st in n.steps:
      if st.pos != nil: own.add st.pos
      if st.cons != nil: own.add st.cons
  of nCall:
    for k in n.kids: linkedBracesInto(k, acc, own, shared)
    linkedBracesInto(n.power, acc, own, shared)
    linkedBracesInto(n.base, acc, own, shared)
    linkedBracesInto(n.times, acc, own, shared)
  else:
    for k in n.kids: linkedBracesInto(k, acc, own, shared)

proc hasLinkedBrace(n: Node): bool =
  var acc, own: seq[Node]
  linkedBracesInto(n, acc, own)
  acc.len > 0

var bareNodesMade: Atomic[int64]

proc bareTag(): string =
  "t" & $bareNodesMade.fetchAdd(1)

proc nodeOf(rt: Runtime; n: Node; sc: Scope): Value =
  let nm = case n.kind
           of nSym: n.sym
           of nStyled: "\\" & n.style & "{" & n.sname & "}"
           else: ""
  if nm.len > 0 and rt.hasFunc(nm): newToken(nm) else: rt.eval(n, sc)

proc graphNode(rt: Runtime; n: Node; sc: Scope): (string, GNode) =
  if n.kind == nNodeId:
    let node = GNode(value: rt.nodeOf(n.kids[0], sc), id: rt.nodeOf(n.kids[1], sc))
    (nodeBase(node.value) & "i" & nodeBase(node.id), node)
  else:
    let node = GNode(value: rt.nodeOf(n, sc))
    (nodeBase(node.value) & "u" & bareTag(), node)

proc graphSetReason*(what: string): string =
  "bold braces define a graph, and each thing in them is two nodes with an edge between them: a \\to b, " &
    "a \\rightarrow b, a \\xrightarrow{w} b or a \\leftrightarrow b, or a \\nrightarrow b for no edge " &
    "from a to b. " & what & " is not one of these. The graph you already have is written by its name, " &
    "a list as (..) or \\lbrace .. \\rbrace."

proc undirectedOp(relOp: string): bool =
  relOp == "\\leftrightarrow"

proc graphEdgeOf(rt: Runtime; e: Node; s: Scope): Node =
  var u = e
  while u != nil and u.kind == nParens: u = u.kids[0]
  if u != nil and u.kind == nWhen:
    let c = rt.eval(u.kids[0], s)
    if c.isNil or c.kind != vkBool:
      fail(writtenOf(u) & ": its condition, " & writtenOf(u.kids[0]) & ", is " &
           (if c.isNil: "nothing" else: kindText(c)) & ", not true or false.")
    if not c.b: return nil
    return rt.graphEdgeOf(u.kids[1], s)
  u

proc edgeGraph(rt: Runtime; e: Node; sc: Scope): Value =
  let (src, srcNode) = rt.graphNode(e.kids[0], sc)
  let (tgt, tgtNode) = rt.graphNode(e.kids[1], sc)
  var w = if e.kids[2] != nil: rt.eval(e.kids[2], sc) else: newFloat(1.0)
  if not w.isNumeric: fail("A weight in a graph is a number, and this one is " & kindText(w) & ".")
  if w.kind == vkInt: w = newFloat(fOf(w))
  Value(kind: vkGraph,
        edges: @[GEdge(src: src, tgt: tgt, srcNode: srcNode, tgtNode: tgtNode, weight: w, relOp: e.relOp)],
        directed: e.directed and e.relOp != notConnected)

proc graphElemKind(e: Node): string =
  var u = e
  while u != nil and u.kind in {nParens, nWhen}: u = u.kids[^1]
  if u.isNil: ""
  elif u.kind == nEdge: "edge"
  else: ""

proc evalGraphSet(rt: Runtime; n: Node; sc: Scope): Value =
  var edges: seq[GEdge]
  var written: seq[Node]
  var directed = false
  for e in n.kids:
    if e != nil and e.kind == nUnsupported: discard rt.eval(e, sc)
    if graphElemKind(e) != "edge": fail(graphSetReason(writtenOf(e)))
    let ed = rt.graphEdgeOf(e, sc)
    if ed != nil:
      let g = rt.edgeGraph(ed, sc)
      edges.add g.edges[0]
      written.add e
      if g.directed: directed = true
  for i, a in edges:
    if a.relOp != notConnected: continue
    for j, b in edges:
      if b.relOp == notConnected: continue
      if (b.src == a.src and b.tgt == a.tgt) or
         (undirectedOp(b.relOp) and b.src == a.tgt and b.tgt == a.src):
        fail(writtenOf(written[i]) & " says there is no edge from " & a.srcNode.shown & " to " &
             a.tgtNode.shown & ", and " & writtenOf(written[j]) & ", in the same graph, makes one.")
  Value(kind: vkGraph, edges: edges, directed: directed)

proc spotCount(cur: Value; fam: string): int =
  if cur.isNil: return 0
  case fam
  of "idx", "spawn": (if cur.isList: cur.items.len else: 0)
  of "node": (if cur.kind == vkGraph: 2 * cur.edges.len else: 0)
  of "edge", "weight": (if cur.kind == vkGraph: cur.edges.len else: 0)
  else: 0

proc aloneText(shown: string): string =
  shown & " is written here by itself, and a position is a position in something: in a list, LIST_{" & shown &
    "}, or in a condition on a list's position, LIST_{(" & shown & " > 1)}."

proc exprText(n: Node): string

proc styleOfFam(fam: string): string =
  for (s, f) in phStyles:
    if f == fam: return s
  "small"

proc stepInto(cur: Value; fam: string; pos: int): Value =
  if pos < 1: fail(notPosition($pos, styleOfFam(fam)))
  let count = spotCount(cur, fam)
  if count == 0: return nil
  let i = pos - 1
  if i >= count: return nil
  var v: Value
  case fam
  of "idx", "spawn": v = cur.items[i]
  of "node":
    let e = cur.edges[i div 2]
    v = (if i mod 2 == 0: e.srcNode else: e.tgtNode).value
  of "edge": v = newStr(cur.edges[i].relOp)
  of "weight": v = cur.edges[i].weight
  else: return nil
  if v.kind == vkFloat and v.f != v.f: return nil
  v

proc runPos(rt: Runtime; whole: string; e: Node; sc: Scope; fam: string): int =
  let v = rt.eval(e, sc)
  let f = if v.isNumeric: v.toFloat else: 0.0
  if f != trunc(f) or f < 1 or f > 9.0e18:
    let shown = exprText(e)
    fail((if whole.len > 0: whole & ": " else: "") &
         notPosition((if shown == $v: shown else: shown & " = " & $v), styleOfFam(fam)))
  int(f)

proc runPastEnd(p, count: int; fam: string): string =
  if fam in ["idx", "spawn"]: "Position " & $p & " (of a list of " & $count & ") is past the end of the list"
  else: "Position " & $p & " (of " & $count & ") is past the last of its " & fam & "s"

proc runText(a, b: int): string = "\\llbracket " & $a & ", " & $b & " \\rrbracket"

proc runsProblem(runs: seq[(int, int)]): string =
  for (a, b) in runs:
    if a > b:
      return "its run of positions starts at " & $a & " and ends at " & $b & ", before it starts: a run of positions " &
        "is \\llbracket FIRST, LAST \\rrbracket, FIRST at most LAST."
  let sorted = runs.sortedByIt(it[0])
  for k in 1 ..< sorted.len:
    let (before, run) = (sorted[k - 1], sorted[k])
    if run[0] <= before[1]:
      let hi = min(run[1], before[1])
      return "its runs " & runText(before[0], before[1]) & " and " & runText(run[0], run[1]) & " overlap at " &
        (if run[0] == hi: "position " & $hi else: "positions " & $run[0] & " to " & $hi) &
        ": runs together in \\bold{[} .. \\bold{]} name each position once."

proc runSpots(rt: Runtime; whole: string; st: Step; cur: Value; sc: Scope;
              reached: var bool; soft = false): seq[Value] =
  reached = true
  var ends: seq[(int, int)]
  for r in st.pos.kids:
    ends.add (rt.runPos(whole, r.kids[0], sc, st.fam), rt.runPos(whole, r.kids[1], sc, st.fam))
  let bad = runsProblem(ends)
  if bad.len > 0: fail(whole & ": " & bad)
  ends.sort(proc (x, y: (int, int)): int = cmp(x[0], y[0]))
  let count = spotCount(cur, st.fam)
  let kindOk = cur.isNil or (case st.fam
                             of "idx", "spawn": cur.isList
                             else: cur.kind == vkGraph)
  if not kindOk and soft:
    reached = false
    return
  if not kindOk:
    let want = case st.fam
               of "idx": "a list"
               of "spawn": "a system's spawns"
               else: "a graph"
    let isA = case cur.kind
              of vkList: "a list"
              of vkGraph: "a graph"
              else: $cur & ", which is neither a list nor a graph"
    failOutput(whole & ": \\" & styleOfFam(st.fam) & "{\\llbracket .. \\rrbracket} is a run of " &
                st.fam & " positions, in " & want & "; here it is in " & isA & ".")
  let last = ends[^1][1]
  if last > count and soft:
    reached = false
    return
  if last > count:
    failUnreached(runPastEnd(count + 1, count, st.fam) & ": " & whole & " runs to " & $last & ".")
  var n = 0
  for (a, b) in ends: n += b - a + 1
  result = newSeqOfCap[Value](n)
  for (a, b) in ends:
    for p in a .. b:
      let nxt = stepInto(cur, st.fam, p)
      if nxt.isNil and soft:
        reached = false
        return @[]
      if nxt.isNil: failUnreached(runPastEnd(p, count, st.fam) & ": " & whole & " runs to " & $last & ".")
      result.add nxt

proc checkCons(rt: Runtime; cons: Node; stepName: string; pos: int; asg: Asg;
               sc: Scope; fresh: seq[string]; rng: int): bool =
  if cons.isNil: return true
  proc tryOnce(extra: Asg): bool =
    let ce = phScope(sc)
    for (n, q) in asg: definePh(ce, n, q)
    for (n, q) in extra: definePh(ce, n, q)
    if stepName.len > 0: definePh(ce, stepName, pos)
    try:
      var c = cons
      while c != nil and c.kind == nParens: c = c.kids[0]
      if stepName.len > 0 and c != nil and c.kind == nRel and c.rop == roEq and c.kids.len == 2:
        for (a, e) in [(c.kids[0], c.kids[1]), (c.kids[1], c.kids[0])]:
          let isName = (a.kind == nStyled and a.sname == stepName) or (a.kind == nSym and a.sym == stepName)
          if isName and stepName notin phNames(e):
            let ev = rt.eval(e, ce)
            if not ev.isNumeric or ev.toFloat != trunc(ev.toFloat) or ev.toFloat < 1 and phNames(e).len == 0:
              fail(notPosition(writtenOf(c) & ": " & $ev, (if a.kind == nStyled: a.style else: "small")))
            break
      let cv = rt.eval(cons, ce)
      if cv.kind == vkNumSet: memberOf(roIn, newInt(int64(pos)), cv).b
      else: cv.toBool
    except PastEndError:
      false
  if fresh.len == 0: return tryOnce(@[])
  if rng <= 0: return false
  var counters = newSeq[int](fresh.len)
  for i in 0 ..< counters.len: counters[i] = 1
  while true:
    var extra: Asg
    for i, nm in fresh: extra.add((name: nm, pos: counters[i]))
    if tryOnce(extra): return true
    var k = fresh.len - 1
    while k >= 0:
      inc counters[k]
      if counters[k] <= rng: break
      counters[k] = 1
      dec k
    if k < 0: return false

proc allKnown(names: seq[string]; asg: Asg; extra: string; fresh: seq[string] = @[]): bool =
  for nm in names:
    if nm != extra and nm notin fresh and lookupAsg(asg, nm) == 0: return false
  true

proc pendOk(rt: Runtime; pd: Pend; asg: Asg; sc: Scope): bool =
  rt.checkCons(pd.cons, pd.stepName, lookupAsg(asg, pd.stepName), asg, sc, pd.fresh, pd.range)

proc blankNames(exprs: seq[Node]; sc: Scope): seq[string] =
  var stepNames, consN: seq[string]
  for ex in exprs:
    for a in accessesOf(ex):
      for st in a.steps:
        if st.name.len > 0 and st.name notin stepNames: stepNames.add st.name
        if st.cons != nil:
          for nm in phNames(st.cons):
            if nm notin consN: consN.add nm
  let bound = boundAsg(sc, consN)
  for nm in consN:
    if nm notin stepNames and lookupAsg(bound, nm) == 0: result.add nm

proc stmtAllowed(rt: Runtime; name: string; pos: int): bool

proc evalPlaceholderBrace(rt: Runtime; brace: Node; outerGiven: seq[Node]; sc: Scope): Value

proc runWhole(a: Node): string = exprText(a)

proc firstLayer(a: Node; root: Value) =
  let fam = a.steps[0].fam
  let what = exprText(a.kids[0])
  if root.isList and fam in ["node", "edge", "weight"]:
    fail(runWhole(a) & ": " & what & " is a list, and \\" & styleOfFam(fam) & " is a position in a graph: a list's " &
         "positions are \\small{idx}.")
  if root.kind == vkGraph and fam == "idx":
    fail(runWhole(a) & ": " & what & " is a graph, and \\small is a position in a list: a graph's positions are its " &
         "nodes, \\underparen{node}, its edges, \\underbrack{edge}, and its weights, \\overbrack{weight}.")

proc enumerate(rt: Runtime; accesses: seq[Node]; sc: Scope; domains: var Table[string, int];
               init: Asg; onEach: OnEach; blank: seq[string]) =
  var roots: seq[Value]
  let rootEnv = phScope(sc)
  for (n, p) in init: definePh(rootEnv, n, p)
  for a in accesses:
    let r = a.kids[0]
    var rootFree = false
    for nm in phNames(r):
      if lookupAsg(init, nm) == 0: rootFree = true
    var rv: Value = nil
    if rootFree and r.kind notin {nBrace, nBold}:
      let rb = Node(kind: nBrace, slots: @[r], kids: @[r])
      rv = rt.withStmt(rb, rootEnv, proc (): Value = rt.evalPlaceholderBrace(rb, @[], rootEnv))
    if rv.isNil: rv = listView(rt.eval(r, rootEnv))
    firstLayer(a, rv)
    roots.add rv
  var reached = newSeq[Value](accesses.len)
  var doms = domains
  proc settlePend(pend: seq[Pend]; asg: Asg; keep: var seq[Pend]): bool =
    for pd in pend:
      if allKnown(phNames(pd.cons), asg, "", pd.fresh):
        if not rt.pendOk(pd, asg, sc): return false
      else:
        keep.add pd
    true
  proc stepPos(st: Step; asg: Asg): int =
    let ce = phScope(sc)
    for (n, q) in asg: definePh(ce, n, q)
    rt.runPos("", st.pos, ce, st.fam)
  proc walk(ai, si: int; cur: Value; asg: Asg; pend: seq[Pend]; runs: seq[RunFrame]) =
    if ai >= accesses.len:
      var rest: seq[Pend]
      if not settlePend(pend, asg, rest): return
      onEach(asg, reached, rest)
      return
    if si == 0:
      walk(ai, 1, roots[ai], asg, pend, runs)
      return
    let steps = accesses[ai].steps
    if si > steps.len:
      if runs.len > 0 and runs[^1].ai == ai:
        var rs = runs
        rs[^1].got.add cur
        let k = rs[^1].got.len
        if k < rs[^1].curs.len:
          walk(ai, rs[^1].si + 1, rs[^1].curs[k], asg, pend, rs)
        else:
          let lst = newList(rs[^1].got)
          rs.setLen(rs.len - 1)
          walk(ai, si, lst, asg, pend, rs)
        return
      var rest: seq[Pend]
      if not settlePend(pend, asg, rest): return
      reached[ai] = cur
      walk(ai + 1, 0, nil, asg, rest, runs)
      return
    let st = steps[si - 1]
    if st.range:
      let ce = phScope(sc)
      for (n, q) in asg: definePh(ce, n, q)
      var reachedAll: bool
      let curs = rt.runSpots(runWhole(accesses[ai]), st, cur, ce, reachedAll, soft = true)
      if not reachedAll: return
      var restNamed = false
      for k in si ..< steps.len:
        if steps[k].name.len > 0 or steps[k].cons != nil or steps[k].range: restNamed = true
      if not restNamed and si == steps.len:
        walk(ai, si + 1, newList(curs), asg, pend, runs)
        return
      var rs = runs
      rs.add RunFrame(ai: ai, si: si, curs: curs)
      walk(ai, si + 1, curs[0], asg, pend, rs)
      return
    let count = spotCount(cur, st.fam)
    var fresh: seq[string]
    if st.cons != nil:
      for nm in phNames(st.cons):
        if nm != st.name and nm in blank and nm notin fresh: fresh.add nm
    let deferred = st.cons != nil and not allKnown(phNames(st.cons), asg, st.name, fresh)
    if st.name.len == 0 or lookupAsg(asg, st.name) > 0:
      let pos = if st.name.len > 0: lookupAsg(asg, st.name)
                elif st.pos != nil: stepPos(st, asg)
                else: int(st.lit)
      var pend2 = pend
      if deferred:
        pend2.add Pend(cons: st.cons, stepName: st.name, fresh: fresh, range: count)
      elif not rt.checkCons(st.cons, st.name, pos, asg, sc, fresh, count): return
      let nxt = stepInto(cur, st.fam, pos)
      if nxt.isNil: return
      walk(ai, si + 1, nxt, asg, pend2, runs)
      return
    doms[st.name] = max(doms.getOrDefault(st.name, 0), count)
    for p in 1 .. count:
      if not rt.stmtAllowed(st.name, p): continue
      var pend2 = pend
      if deferred:
        pend2.add Pend(cons: st.cons, stepName: st.name, fresh: fresh, range: count)
      elif not rt.checkCons(st.cons, st.name, p, asg, sc, fresh, count): continue
      let nxt = stepInto(cur, st.fam, p)
      if nxt.isNil: continue
      var asg2 = asg
      asg2.add((name: st.name, pos: p))
      walk(ai, si + 1, nxt, asg2, pend2, runs)
  walk(0, 0, nil, init, @[], @[])
  domains = doms

proc evalWith(rt: Runtime; expr: Node; accesses: seq[Node]; reached: seq[Value];
              asg: Asg; sc: Scope; step = 0; maybe = false): Value =
  let local = rowScope(sc, asg, step)
  for i in 0 ..< accesses.len: local.subst.add((n: accesses[i], v: reached[i]))
  if maybe: rt.evalMaybe(expr, local) else: rt.eval(expr, local)

proc isHole(v: Value): bool =
  v.isNil or v.kind == vkNone or (v.kind == vkFloat and v.f != v.f)

proc braceHole(v: Value): bool =
  v.isNil or (v.kind == vkNone and v.hole)

proc holeV(): Value =
  newHole()

proc splitAnd(n: Node; acc: var seq[Node]) =
  if n.isNil: return
  if n.kind == nParens: splitAnd(n.kids[0], acc)
  elif n.kind == nLogic and n.lop == loAnd:
    splitAnd(n.kids[0], acc)
    splitAnd(n.kids[1], acc)
  else: acc.add n

proc stepText(st: Step): string =
  if st.cons != nil: return exprText(st.cons)
  if st.range:
    var rs: seq[string]
    for r in st.pos.kids:
      rs.add "\\llbracket " & exprText(r.kids[0]) & ", " & exprText(r.kids[1]) & " \\rrbracket"
    return "\\" & styleOfFam(st.fam) & "{" &
      (if st.runs: "\\bold{[}" & rs.join(", ") & "\\bold{]}" else: rs.join(", ")) & "}"
  if st.name.len > 0: return "\\" & styleOfFam(st.fam) & "{" & st.name & "}"
  if st.pos != nil and st.pos.kind == nSym and isSomeName(st.pos.sym):
    return "\\" & styleOfFam(st.fam) & "{" & st.pos.sym & "}"
  if st.pos != nil: return exprText(st.pos)
  if st.fam == "idx": $st.lit else: "\\" & styleOfFam(st.fam) & "{" & $st.lit & "}"

proc exprTextBare(n: Node): string

proc exprText(n: Node): string =
  if n.isNil: return "?"
  if n.bracketed:
    let t = exprTextBare(n)
    return "[" & (if n.kind in {nBin, nRel}: t[1 .. ^2] else: t) & "]"
  if n.inParens and n.kind notin {nRel, nBin, nParens, nTuple}: return "(" & exprTextBare(n) & ")"
  exprTextBare(n)

proc templateText(n: Node): string =
  result = "\\textrm{"
  for k in n.kids:
    if k.kind != nStr or k.isText:
      result.add "$" & exprText(k) & "$"
      continue
    for r in k.str.runes:
      result.add (case r.int
                  of ord('{'): "$\\mathnormal{\\lbrace}$"
                  of ord('}'): "$\\mathnormal{\\rbrace}$"
                  of ord('\\'): "$\\mathnormal{\\backslash}$"
                  of ord('$'): "$\\mathnormal{\\$}$"
                  elif r.int < 0x80: $r
                  else: "$\\mathnormal{U+" & r.int.toHex(6).strip(trailing = false, chars = {'0'}).align(4, '0') & "}$")
  result.add "}"

proc exprTextBare(n: Node): string =
  case n.kind
  of nStyled: "\\" & n.style & "{" & n.sname & "}"
  of nSym: n.sym
  of nNum: (if n.decimal: (if n.written.len > 0: n.written else: plainFloat(n.num))
            elif n.ivalOk: $n.ival else: n.bigText)
  of nRel: "(" & exprText(n.kids[0]) & " " & n.ropText & " " & exprText(n.kids[1]) & ")"
  of nBin:
    let op = if n.bop == boCross: "\\bold{\\times}" else: n.bopText
    "(" & exprText(n.kids[0]) & " " & op & " " & exprText(n.kids[1]) & ")"
  of nParens: "(" & exprText(n.kids[0]) & ")"
  of nMatrix:
    var rows: seq[string]
    var k = 0
    for len in n.rowLens:
      var cells: seq[string]
      for _ in 0 ..< len:
        cells.add exprText(n.kids[k])
        inc k
      rows.add cells.join(" & ")
    "\\begin{pmatrix} " & rows.join(" \\\\ ") & " \\end{pmatrix}"
  of nIdentity: "\\mathbb{I}_{" & exprText(n.kids[0]) & "}"
  of nNorm:
    "\\lVert " & exprText(n.kids[0]) & " \\rVert" &
      (if n.kids[1] != nil: "_{" & exprText(n.kids[1]) & "}" else: "")
  of nInner:
    var parts: seq[string]
    for k in n.kids: parts.add exprText(k)
    "\\langle " & parts.join(", ") & " \\rangle"
  of nTranspose: exprText(n.kids[0]) & "^{\\mathsf{T}}"
  of nBigFold: writtenBare(n)
  of nTuple:
    if n.inPlaceTemplate: return templateText(n)
    var parts: seq[string]
    for k in n.kids: parts.add exprText(k)
    "(" & parts.join(", ") & ")"
  of nStr:
    if n.isText: "\\text{" & n.str & "}"
    elif n.str == anyText: anyText
    elif n.str.startsWith("\\"): "\\boxed{" & n.str & "}"
    else: "\\textsf{" & n.str & "}"
  of nIndex:
    let k = n.kids[1]
    exprText(n.kids[0]) & "_{" &
      (if k != nil and (k.kind == nNum or not n.bareSub): "\\small{" & exprText(k) & "}"
       else: exprText(k)) & "}"
  of nCall:
    var parts: seq[string]
    for k in n.kids: parts.add exprText(k)
    n.fname & "(" & parts.join(", ") & ")"
  of nBrace: "\\lbrace ... \\rbrace"
  of nBold: "\\bold{(} ... \\bold{)}"
  of nAccess:
    var parts: seq[string]
    for st in n.steps: parts.add stepText(st)
    exprText(n.kids[0]) & "_{" & parts.join(",") & "}"
  of nWhen:
    (if n.whenParens: "(" & exprText(n.kids[0]) & ")" else: "[" & exprText(n.kids[0]) & "]") &
      " \\mapsto (" & exprText(n.kids[1]) & ")"
  of nFallback:
    var parts: seq[string]
    for k in n.kids:
      parts.add(if k != nil and k.kind in {nWhen, nFallback} and not k.inParens: "(" & exprText(k) & ")"
                else: exprText(k))
    parts.join(" \\rightarrowtriangle ")
  else: writtenBare(n)

proc claimHolds(v: Value; part: Node): bool =
  if v.isNil: return false
  if v.kind == vkBool: return v.b
  fail("What follows \\mid is a statement, true or false (a comparison, \\in, ...), and " & exprText(part) &
       " gives " & $v & ", not a truth value.")

proc stmtDead(rt: Runtime; name: string; pos: int): bool

type
  Entry = tuple[asg: Asg, v: Value, pend: seq[Pend]]
  LineUp = object
    accNode: seq[Node]
    accEntries: seq[seq[Entry]]
    accNames: seq[seq[string]]
    slotAccs: seq[seq[int]]
    sel: seq[seq[int]]
    rowAsg: seq[Asg]
    own: bool

proc lineUp(rt: Runtime; slots: seq[Node]; sc: Scope; blank: seq[string];
            ranges: var Table[string, int]): LineUp =
  var accNode: seq[Node]
  var accEntries: seq[seq[Entry]]
  var accNames: seq[seq[string]]
  var slotAccs = newSeq[seq[int]](slots.len)
  var own = false
  for k, sl in slots:
    if phNames(sl).len == 0: continue
    for a in accessesOf(sl):
      let bound = boundAsg(sc, namedSteps(a))
      var names: seq[string]
      for nm in namedSteps(a):
        if lookupAsg(bound, nm) == 0: names.add nm
      if names.len > 0: own = true
      var entries: seq[Entry]
      var doms = initTable[string, int]()
      let onEach = proc (asg: Asg; reached: seq[Value]; pd: seq[Pend]) =
        entries.add((asg: asg, v: reached[0], pend: pd))
      rt.enumerate(@[a], sc, doms, bound, onEach, blank)
      for nm, c in doms:
        ranges[nm] = if nm in ranges: min(ranges[nm], c) else: c
      slotAccs[k].add accNode.len
      accNode.add a
      accEntries.add entries
      accNames.add names
  let nA = accNode.len
  var accPend = newSeq[seq[Pend]](nA)
  var linkNames = newSeq[seq[string]](nA)
  for i in 0 ..< nA:
    linkNames[i] = accNames[i]
    for e in accEntries[i]:
      for pd in e.pend:
        var seen = false
        for q in accPend[i]:
          if q.cons == pd.cons: seen = true
        if not seen: accPend[i].add pd
    for pd in accPend[i]:
      for nm in phNames(pd.cons):
        if nm notin linkNames[i]: linkNames[i].add nm
  var follows = newSeq[bool](nA)
  for i in 0 ..< nA:
    if accNames[i].len == 0 or nA < 2: continue
    var walkedElsewhere: seq[string]
    for j in 0 ..< nA:
      if j != i:
        for nm in accNames[j]:
          if nm notin walkedElsewhere: walkedElsewhere.add nm
    var all = true
    for nm in accNames[i]:
      if nm in walkedElsewhere:
        all = false
        break
      var fixed = false
      for st in accNode[i].steps:
        if st.name == nm and st.cons != nil:
          var c = st.cons
          while c.kind == nParens: c = c.kids[0]
          if c.kind == nRel and c.rop == roEq:
            for (a, b) in [(c.kids[0], c.kids[1]), (c.kids[1], c.kids[0])]:
              var lhs: seq[string]
              phNamesInto(a, lhs)
              let rhs = phNames(b)
              if a.kind in {nStyled, nSym} and lhs == @[nm] and nm notin rhs and rhs.len > 0:
                var ok = true
                for x in rhs:
                  if x notin walkedElsewhere: ok = false
                if ok: fixed = true
      if not fixed:
        all = false
        break
    follows[i] = all
  var comp = newSeq[int](nA)
  for i in 0 ..< nA: comp[i] = i
  proc find(x: int): int =
    var y = x
    while comp[y] != y: y = comp[y]
    y
  for i in 0 ..< nA:
    if follows[i]: continue
    for j in i + 1 ..< nA:
      if follows[j]: continue
      for nm in linkNames[i]:
        if nm in linkNames[j]:
          comp[find(j)] = find(i)
          break
  var compOrder: seq[int]
  for i in 0 ..< nA:
    if not follows[i] and find(i) notin compOrder: compOrder.add find(i)
  proc project(asg: Asg; names: seq[string]): Asg =
    for (n, p) in asg:
      if n in names: result.add((name: n, pos: p))
  proc agrees(a, b: Asg): bool =
    for (n, p) in a:
      let q = lookupAsg(b, n)
      if q > 0 and q != p: return false
    true
  var compRows: seq[seq[seq[int]]]
  var compMembers: seq[seq[int]]
  for c in compOrder:
    var members: seq[int]
    for i in 0 ..< nA:
      if find(i) == c: members.add i
    var shared: seq[string]
    for i in members:
      for nm in accNames[i]:
        if nm in shared: continue
        var uses = 0
        for j in members:
          if nm in linkNames[j]: inc uses
        if uses >= 2: shared.add nm
    var compPend: seq[Pend]
    for i in members:
      for pd in accPend[i]:
        compPend.add pd
        for nm in phNames(pd.cons):
          if nm notin shared: shared.add nm
    var keys: seq[Asg] = @[newSeq[tuple[name: string, pos: int]]()]
    for i in members:
      var projs: seq[Asg]
      for e in accEntries[i]:
        let pr = project(e.asg, shared)
        if pr notin projs: projs.add pr
      var nk: seq[Asg]
      for k0 in keys:
        for pr in projs:
          if agrees(pr, k0):
            var m = k0
            for (n, p) in pr:
              if lookupAsg(m, n) == 0: m.add((name: n, pos: p))
            if m notin nk: nk.add m
      keys = nk
    if compPend.len > 0:
      var kept: seq[Asg]
      for key in keys:
        var ok = true
        for pd in compPend:
          if not allKnown(phNames(pd.cons), key, "", pd.fresh):
            fail("A fault in rqsl, not in the program: the condition " & exprText(pd.cons) & " was given " &
                 "a name that is neither walked nor fresh.")
          if not rt.pendOk(pd, key, sc):
            ok = false
            break
        if ok: kept.add key
      keys = kept
    var rows: seq[seq[int]]
    for key in keys:
      var lists: seq[seq[int]]
      var longest = 0
      for i in members:
        var l: seq[int]
        for ei, e in accEntries[i]:
          if agrees(project(e.asg, shared), key): l.add ei
        lists.add l
        longest = max(longest, l.len)
      for r in 0 ..< longest:
        var row = newSeq[int](nA)
        for x in 0 ..< nA: row[x] = -1
        for mi, i in members:
          if r < lists[mi].len: row[i] = lists[mi][r]
        rows.add row
    compRows.add rows
    compMembers.add members
  var total = 0
  for rows in compRows: total = max(total, rows.len)
  if nA == 0: total = 1
  result.accNode = accNode
  result.accEntries = accEntries
  result.accNames = accNames
  result.slotAccs = slotAccs
  result.own = own
  for r in 0 ..< total:
    var sel = newSeq[int](nA)
    for x in 0 ..< nA: sel[x] = -1
    for ci, rows in compRows:
      if r < rows.len:
        for i in compMembers[ci]: sel[i] = rows[r][i]
    var rowAsg: Asg
    for i in 0 ..< nA:
      if sel[i] >= 0:
        for (n, p) in accEntries[i][sel[i]].asg:
          if lookupAsg(rowAsg, n) == 0: rowAsg.add((name: n, pos: p))
    for i in 0 ..< nA:
      if not follows[i]: continue
      for ei, e in accEntries[i]:
        if not agrees(e.asg, rowAsg): continue
        var full = rowAsg
        for (n, p) in e.asg:
          if lookupAsg(full, n) == 0: full.add((name: n, pos: p))
        var ok = true
        for pd in accPend[i]:
          if allKnown(phNames(pd.cons), full, "", pd.fresh) and not rt.pendOk(pd, full, sc):
            ok = false
            break
        if ok:
          sel[i] = ei
          for (n, p) in e.asg:
            if lookupAsg(rowAsg, n) == 0: rowAsg.add((name: n, pos: p))
          break
    result.sel.add sel
    result.rowAsg.add rowAsg

proc deadSpotsFor(rt: Runtime; filter: seq[Node]; slots: seq[Node]; sc: Scope;
                  lu: LineUp; onlyRow = 0): Table[string, HashSet[int]] =
  var parts: seq[Node]
  for f in filter: splitAnd(f, parts)
  if parts.len == 0: return
  let blankAll = blankNames(slots & parts, sc)
  var leftNames: seq[string]
  for sl in slots: allNamesInto(sl, leftNames)
  let rowFixed = rowFixedNames(sc)
  let outerStep = linkedStep(sc)
  var lineNames: seq[string]
  for ns in lu.accNames:
    for nm in ns:
      if nm notin lineNames: lineNames.add nm
  var rowIdx: seq[int]
  if onlyRow > 0:
    if onlyRow <= lu.rowAsg.len: rowIdx.add onlyRow - 1
  else:
    for r in 0 ..< lu.rowAsg.len: rowIdx.add r
  var ruled = initTable[string, HashSet[int]]()
  var domains = initTable[string, int]()
  var domainsDone = false
  proc spotsOf(nm: string; part: Node): seq[int] =
    let ctx = rt.stmt
    if ctx != nil and ctx.limits and nm in ctx.allowed:
      for p in ctx.allowed[nm]: result.add p
      for i in 1 ..< result.len:
        var j = i
        while j > 0 and result[j - 1] > result[j]:
          swap(result[j - 1], result[j])
          dec j
      return
    if not domainsDone:
      domainsDone = true
      for sl in slots:
        let accs = accessesOf(sl)
        if accs.len > 0:
          let onEach = proc (a: Asg; r: seq[Value]; pd: seq[Pend]) = discard
          rt.enumerate(accs, sc, domains, boundAsg(sc, phNames(sl)), onEach, blankAll)
    if nm notin domains:
      fail("Filter part " & exprText(part) & " uses \\" & nm & ", which is the position of no list there.")
    for p in 1 .. domains[nm]:
      if rt.stmtAllowed(nm, p): result.add p
  proc eachOf(names: seq[string]; spots: seq[seq[int]]; base: Asg; body: proc (a: Asg): bool) =
    for sp in spots:
      if sp.len == 0: return
    var at = newSeq[int](names.len)
    while true:
      var asg = base
      for i, nm in names: asg.add((name: nm, pos: spots[i][at[i]]))
      if body(asg): return
      var k = names.len - 1
      while k >= 0:
        inc at[k]
        if at[k] < spots[k].len: break
        at[k] = 0
        dec k
      if k < 0: return
  proc rule(nm: string; q: int) =
    ruled.mgetOrPut(nm, initHashSet[int]()).incl q
  for t in parts:
    let what = unsupportedIn(t)
    if what.len > 0: cannotUse(what)
    let accesses = accessesOf(t)
    var names = phNames(t)
    var walked: seq[string]
    for a in accesses:
      for nm in namedSteps(a):
        if nm notin names: names.add nm
        if nm notin walked: walked.add nm
      for st in a.steps:
        if st.cons != nil:
          for nm in phNames(st.cons):
            if nm notin names: names.add nm
    var allN = names
    var inPart, ownClocks: seq[Node]
    linkedBracesInto(t, inPart, ownClocks)
    for nb in inPart:
      var deep: seq[string]
      allNamesInto(nb, deep)
      for nm in deep:
        if nm notin allN: allN.add nm
    let bound = boundAsg(sc, allN)
    var iterating, freeCounted, freeNames: seq[string]
    for nm in allN:
      let fixed = lookupAsg(bound, nm) > 0
      if fixed and nm notin rowFixed: continue
      if nm in leftNames: iterating.add nm
      elif not fixed and nm in names and nm notin blankAll:
        freeNames.add nm
        if nm notin walked: freeCounted.add nm
    var freeSpots: seq[seq[int]]
    for nm in freeCounted: freeSpots.add spotsOf(nm, t)
    if iterating.len == 0: continue
    var targets: seq[string]
    if accesses.len == 0:
      if iterating.len > 1:
        var direct = false
        for nm in iterating:
          if nm in names: direct = true
        if direct:
          fail("Filter part " & exprText(t) & " tests several placeholders at once, and which one's position it " &
              "leaves out is not clear.")
        for nb in inPart:
          var inner: seq[Node]
          allAccessesInto(nb, inner)
          for a in inner:
            for i in countdown(a.steps.high, 0):
              let nm = a.steps[i].name
              if nm.len > 0 and nm in iterating:
                if nm notin targets: targets.add nm
                break
        if targets.len == 0: targets = iterating
      else:
        targets = iterating
    else:
      for a in accesses:
        for i in countdown(a.steps.high, 0):
          let nm = a.steps[i].name
          if nm.len > 0 and nm in iterating:
            if nm notin targets: targets.add nm
            break
        for st in a.steps:
          if st.cons != nil:
            for nm in phNames(st.cons):
              if nm in iterating and nm notin walked and nm notin targets: targets.add nm
    var rowNames, others: seq[string]
    for nm in iterating:
      if nm in rowFixed and lookupAsg(bound, nm) > 0: continue
      if nm in lineNames: rowNames.add nm
      else: others.add nm
    var otherSpots: seq[seq[int]]
    for nm in others: otherSpots.add spotsOf(nm, t)
    var ownCons: seq[Node]
    for a in accesses:
      for st in a.steps:
        if st.cons.isNil: continue
        var inner = true
        for nm in phNames(st.cons):
          if nm notin iterating and lookupAsg(bound, nm) == 0: inner = false
        if inner and (st.name.len == 0 or st.name in iterating): ownCons.add st.cons
    let part = t
    let nested = inPart.len > 0
    var checks: seq[tuple[base: Asg, step: int]]
    if rowNames.len == 0 and not nested:
      checks.add((base: bound, step: outerStep))
    else:
      var seen = initHashSet[string]()
      for r in rowIdx:
        let rasg = lu.rowAsg[r]
        var base = bound
        var missing = false
        var key = ""
        for nm in rowNames:
          let q = lookupAsg(rasg, nm)
          if q == 0:
            missing = true
          else:
            base.add((name: nm, pos: q))
            key.add nm & "=" & $q & ";"
        if missing:
          for nm in targets:
            let q = lookupAsg(base, nm)
            if q > 0: rule(nm, q)
          continue
        let step = if lu.own: r + 1 else: outerStep
        if nested: key.add "@" & $step
        if key in seen: continue
        seen.incl key
        checks.add((base: base, step: step))
    for chk in checks:
      let base = chk.base
      let step = chk.step
      let onCombo = proc (combo: Asg): bool =
        for c in ownCons:
          let pe = rowScope(sc, combo, 0)
          var ok = false
          try:
            ok = rt.eval(c, pe).toBool
          except PastEndError:
            ok = false
          if not ok: return false
        var holds = false
        let onFree = proc (init: Asg): bool =
          for (n, q) in init:
            if n in freeNames and rt.stmtDead(n, q): return false
          if accesses.len == 0:
            let pe = rowScope(sc, init, step)
            var v: Value = nil
            try:
              v = rt.eval(part, pe)
            except PastEndError:
              v = nil
            holds = claimHolds(v, part)
            return holds
          var ignored = initTable[string, int]()
          let onEach = proc (asg: Asg; reached: seq[Value]; pd: seq[Pend]) =
            if holds: return
            for (n, q) in asg:
              if n in freeNames and rt.stmtDead(n, q): return
            var v: Value = nil
            try:
              v = rt.evalWith(part, accesses, reached, asg, sc, step)
            except PastEndError:
              v = nil
            if claimHolds(v, part): holds = true
          rt.enumerate(accesses, sc, ignored, init, onEach, blankAll)
          holds
        eachOf(freeCounted, freeSpots, combo, onFree)
        if not holds:
          for nm in targets:
            let q = lookupAsg(combo, nm)
            if q > 0: rule(nm, q)
        false
      eachOf(others, otherSpots, base, onCombo)
  ruled

proc filterSlots(b: Node): seq[Node] =
  if b.slots.len == 1:
    var u = b.slots[0]
    while u.kind == nParens: u = u.kids[0]
    if u.kind == nAccess and u.steps.len == 1 and u.steps[0].positions and
       u.kids[0].kind == nBrace:
      return u.kids[0].slots
  b.slots

proc isPositionsWalk(a: Node): bool =
  a.steps.len == 1 and a.steps[0].positions and a.steps[0].name.len > 0

proc reachSpots(rt: Runtime; accs: seq[Node]; sc: Scope; blank: seq[string]): Table[string, HashSet[int]] =
  proc reachOf(a: Node; res: var Table[string, HashSet[int]]) =
    var seen = initTable[string, HashSet[int]]()
    var ignored = initTable[string, int]()
    let init = boundAsg(sc, namedSteps(a))
    let onEach = proc (asg: Asg; r: seq[Value]; pd: seq[Pend]) =
      for (n, p) in asg:
        if lookupAsg(init, n) == 0: seen.mgetOrPut(n, initHashSet[int]()).incl(p)
    rt.enumerate(@[a], sc, ignored, init, onEach, blank)
    for nm in namedSteps(a):
      if lookupAsg(init, nm) > 0: continue
      let s = seen.getOrDefault(nm, initHashSet[int]())
      if nm in res: res[nm] = res[nm] * s
      else: res[nm] = s
  var walks: seq[Node]
  for a in accs:
    if isPositionsWalk(a): walks.add a
    else: reachOf(a, result)
  for a in walks:
    let st = a.steps[0]
    let nm = st.name
    if lookupAsg(boundAsg(sc, @[nm]), nm) > 0: continue
    var onlyOwn = true
    if st.cons != nil:
      for x in phNames(st.cons):
        if x != nm: onlyOwn = false
    if nm notin result or not onlyOwn:
      reachOf(a, result)
    elif st.cons != nil:
      var kept = initHashSet[int]()
      for p in result[nm]:
        if rt.checkCons(st.cons, nm, p, @[], sc, @[], 0): kept.incl p
      result[nm] = kept

const settleRounds = 16

proc deadWalk(rt: Runtime; n: Node; sc: Scope; dead: var Table[string, HashSet[int]])

proc prepareStmt(rt: Runtime; at: Scope) =
  let ctx = rt.stmt
  if ctx.isNil or ctx.ready or ctx.computing: return
  let sc = if ctx.scope != nil: ctx.scope else: at
  ctx.computing = true
  defer:
    ctx.computing = false
    ctx.ready = true
    ctx.limits = true
  var accs: seq[Node]
  allAccessesInto(ctx.root, accs, shared = true)
  if accs.len == 0: return
  let blank = blankNames(accs, sc)
  ctx.limits = false
  ctx.allowed = initTable[string, HashSet[int]]()
  ctx.dead = initTable[string, HashSet[int]]()
  for round in 1 .. settleRounds:
    while true:
      var nxt = rt.reachSpots(accs, sc, blank)
      if ctx.limits:
        for nm, spots in ctx.allowed:
          if nm in nxt: nxt[nm] = nxt[nm] * spots
          else: nxt[nm] = spots
      let same = ctx.limits and nxt == ctx.allowed
      ctx.allowed = nxt
      ctx.limits = true
      if same: break
    var dead = initTable[string, HashSet[int]]()
    rt.deadWalk(ctx.root, sc, dead)
    for nm, spots in ctx.dead:
      for p in spots: dead.mgetOrPut(nm, initHashSet[int]()).incl p
    if dead == ctx.dead: return
    ctx.dead = dead
  fail("The positions this can use cannot be settled: the positions its conditions after \\mid leave out keep " &
      "changing which positions the rest of it can reach.")

proc stmtAllowed(rt: Runtime; name: string; pos: int): bool =
  let ctx = rt.stmt
  if ctx.isNil or not ctx.limits: return true
  ctx.allowed.withValue(name, s):
    return pos in s[]
  true

proc stmtDead(rt: Runtime; name: string; pos: int): bool =
  let ctx = rt.stmt
  if ctx.isNil: return false
  ctx.dead.withValue(name, s):
    return pos in s[]
  false

proc braceClaimable(slots: seq[Node]): bool =
  if slots.len == 0: return false
  var carried: seq[string]
  var anyPh = false
  for sl in slots:
    if phNames(sl).len > 0: anyPh = true
    for a in accessesOf(sl):
      for nm in namedSteps(a):
        if nm notin carried: carried.add nm
      for st in a.steps:
        if st.cons != nil:
          for nm in phNames(st.cons):
            if nm notin carried: carried.add nm
  if not anyPh: return false
  for sl in slots:
    for nm in phNames(sl):
      if nm notin carried: return false
  true

proc withUnseen(slots, filterParts: seq[Node]; sc: Scope): seq[Node] =
  result = slots
  var walked: seq[string]
  for sl in slots:
    for a in accessesOf(sl):
      for nm in namedSteps(a):
        if nm notin walked: walked.add nm
  var wanted: seq[string]
  for nm in blankNames(slots, sc):
    if nm notin walked: wanted.add nm
  if wanted.len == 0: return
  for f in filterParts:
    for a in accessesOf(f):
      var carries = false
      for nm in namedSteps(a):
        if nm in wanted: carries = true
      if carries and a notin result: result.add a

proc deadForBrace(rt: Runtime; b: Node; sc: Scope; dead: var Table[string, HashSet[int]]) =
  let outerStep = linkedStep(sc)
  var parts: seq[Node]
  for f in b.given: splitAnd(f, parts)
  var ranges = initTable[string, int]()
  let lu = rt.lineUp(withUnseen(b.slots, parts, sc), sc, blankNames(b.slots & parts, sc), ranges)
  let claimable = braceClaimable(b.slots)
  let onlyRow = if claimable and outerStep > 0 and lu.own: outerStep else: 0
  if b.given.len > 0:
    let fs = filterSlots(b)
    var flu = lu
    if fs != b.slots:
      var r2 = initTable[string, int]()
      flu = rt.lineUp(fs, sc, blankNames(fs & parts, sc), r2)
    for nm, spots in rt.deadSpotsFor(b.given, fs, sc, flu, onlyRow):
      for p in spots: dead.mgetOrPut(nm, initHashSet[int]()).incl p
  if not claimable:
    for k in b.kids: rt.deadWalk(k, sc, dead)
    for g in b.given: rt.deadWalk(g, sc, dead)
    return
  for r in 0 ..< lu.rowAsg.len:
    if onlyRow > 0 and r + 1 != onlyRow: continue
    let rs = rowScope(sc, lu.rowAsg[r], if lu.own: r + 1 else: outerStep)
    for sl in b.slots: rt.deadWalk(sl, rs, dead)
    for g in b.given: rt.deadWalk(g, rs, dead)

proc deadWalk(rt: Runtime; n: Node; sc: Scope; dead: var Table[string, HashSet[int]]) =
  var acc, own: seq[Node]
  linkedBracesInto(n, acc, own, shared = true)
  for b in acc: rt.deadForBrace(b, sc, dead)
  if own.len > 0:
    let other = phScope(sc)
    for o in own:
      if o.kind in {nBold, nGraphSet}:
        for k in o.kids: rt.deadWalk(k, other, dead)
      else:
        rt.deadWalk(o, other, dead)

proc braceRows(rt: Runtime; slots: seq[Node]; filter: seq[Node]; sc: Scope;
               ranges: var Table[string, int]; own: var bool; raw = false;
               marked: Node = nil): seq[seq[Value]] =
  rt.prepareStmt(sc)
  var filterParts: seq[Node]
  for f in filter: splitAnd(f, filterParts)
  let blankHere = blankNames(slots & filterParts, sc)
  let slots0 = slots
  let slots = withUnseen(slots0, filterParts, sc)
  let nShown = slots0.len
  let lu = rt.lineUp(slots, sc, blankHere, ranges)
  own = lu.own
  let outerStep = linkedStep(sc)
  let onlyRow = if outerStep > 0 and lu.own: outerStep else: 0
  var dead = rt.deadSpotsFor(filter, slots, sc, lu, onlyRow)
  if rt.stmt != nil:
    for nm, spots in rt.stmt.dead:
      for p in spots: dead.mgetOrPut(nm, initHashSet[int]()).incl p
  var fixedVal = newSeq[Value](slots.len)
  var perRow = newSeq[bool](slots.len)
  for k, sl in slots:
    if phNames(sl).len == 0:
      if hasLinkedBrace(sl): perRow[k] = true
      else:
        fixedVal[k] = rt.evalMaybe(sl, sc)
  proc rowOf(r: int; rt: Runtime): seq[Value] =
    let sel = lu.sel[r]
    let rowAsg = lu.rowAsg[r]
    let step = if lu.own: r + 1 else: outerStep
    var outRow: seq[Value]
    var gone = false
    for k in nShown ..< slots.len:
      for i in lu.slotAccs[k]:
        if sel[i] < 0: gone = true
        else:
          for (n, p) in lu.accEntries[i][sel[i]].asg:
            if n in dead and p in dead[n]: gone = true
    for k, sl in slots:
      if k >= nShown: break
      if gone:
        outRow.add (if raw: nil else: holeV())
        continue
      if lu.slotAccs[k].len == 0:
        if fixedVal[k] != nil:
          if isNothing(fixedVal[k]):
            if raw: outRow.add nil
            continue
          outRow.add fixedVal[k]
          continue
        if perRow[k]:
          let bv = rt.evalWith(sl, @[], @[], rowAsg, sc, step, maybe = true)
          if isNothing(bv):
            if raw: outRow.add nil
            continue
          outRow.add (if raw: bv elif braceHole(bv): holeV() else: bv)
          continue
        var missing, deadHere = false
        for nm in phNames(sl):
          let q = lookupAsg(rowAsg, nm)
          if q == 0: missing = true
          elif nm in dead and q in dead[nm]: deadHere = true
        if missing or deadHere:
          outRow.add (if raw: nil else: holeV())
          continue
        let bv = rt.evalWith(sl, @[], @[], rowAsg, sc, step, maybe = true)
        if isNothing(bv):
          if raw: outRow.add nil
          continue
        outRow.add (if raw: bv elif braceHole(bv): holeV() else: bv)
        continue
      var hole = false
      var reached: seq[Value]
      var accs: seq[Node]
      for i in lu.slotAccs[k]:
        if sel[i] < 0:
          hole = true
          break
        let e = lu.accEntries[i][sel[i]]
        for (n, p) in e.asg:
          if n in dead and p in dead[n]: hole = true
        if hole: break
        reached.add e.v
        accs.add lu.accNode[i]
      if hole:
        outRow.add (if raw: nil else: holeV())
        continue
      var single = sl
      while single.kind == nParens: single = single.kids[0]
      let v = if accs.len == 1 and single == accs[0]: reached[0]
              else: rt.evalWith(sl, accs, reached, rowAsg, sc, step, maybe = true)
      if isNothing(v):
        if raw: outRow.add nil
        continue
      outRow.add (if raw: v elif braceHole(v): holeV() else: v)
    outRow
  let nRows = lu.sel.len
  if marked != nil and marked.parTerms and compiledMode and threadBudget > 1 and
     nRows >= (if marked.parFine: 2 else: parRowsMin):
    var rows = newSeq[seq[Value]](nRows)
    if reportParallel:
      stderr.writeLine "PARALLEL: a brace of " & $nRows & " rows on " & $threadBudget & " threads"
    for r in parallelIndexed(nRows, proc (r: int) = rows[r] = rowOf(r, rt.forTask())):
      rows[r] = rowOf(r, rt)
    return rows
  for r in 0 ..< nRows: result.add rowOf(r, rt)

proc clearRows(rows: seq[seq[Value]]; nslots = 1): Value =
  var outv: seq[Value]
  for row in rows:
    var anyLive = false
    for v in row:
      if not braceHole(v): anyLive = true
    if not anyLive: continue
    var r = row
    for k in 0 ..< r.len:
      if r[k] != nil and r[k].kind == vkNone and r[k].hole: r[k] = newNone()
    if r.len == 1 and nslots <= 1: outv.add r[0]
    else: outv.add newList(r)
  newList(outv)

proc evalPlaceholderBrace(rt: Runtime; brace: Node; outerGiven: seq[Node]; sc: Scope): Value =
  if not braceClaimable(brace.slots): return nil
  var ranges = initTable[string, int]()
  var own = false
  let rows = rt.braceRows(brace.slots, brace.given & outerGiven, sc, ranges, own, marked = brace)
  let step = linkedStep(sc)
  if step > 0 and own:
    if step <= rows.len: return clearRows(@[rows[step - 1]], brace.slots.len)
    return newList(newSeq[Value]())
  clearRows(rows, brace.slots.len)

proc evalBraceIn(rt: Runtime; n: Node; sc: Scope): Value

proc evalBrace(rt: Runtime; n: Node; sc: Scope): Value =
  try:
    rt.evalBraceIn(n, sc)
  except PastEndError as e:
    failOutput(e.msg)
  except KindError as e:
    fail(e.msg)

proc evalBraceIn(rt: Runtime; n: Node; sc: Scope): Value =
  rt.prepareStmt(sc)
  let v = rt.evalPlaceholderBrace(n, @[], sc)
  if v != nil: return v
  var anyPh, anyCarried = false
  for sl in n.slots:
    if phNames(sl).len > 0: anyPh = true
    if accessesOf(sl).len > 0: anyCarried = true
  if anyPh and anyCarried:
    fail("A placeholder in \\lbrace .. \\rbrace is a position in a list, LIST_{\\small{idx}}, and in " & writtenOf(n) & " one is in none.")
  if n.given.len > 0:
    var givenPh = false
    for g in n.given:
      if phNames(g).len > 0: givenPh = true
  var elems: seq[Value]
  for e in n.kids:
    let v = rt.evalMaybe(e, sc)
    if not isNothing(v): elems.add v
  newList(elems)

proc evalBold(rt: Runtime; n: Node; sc: Scope): Value =
  rt.prepareStmt(sc)
  let sc = phScope(sc)
  let e = n.kids[0]
  let accs = accessesOf(e)
  var carried: seq[string]
  for a in accs:
    for nm in namedSteps(a):
      if nm notin carried: carried.add nm
    for st in a.steps:
      if st.cons != nil:
        for nm in phNames(st.cons):
          if nm notin carried: carried.add nm
  let names = phNames(e)
  for nm in names:
    if nm notin carried:
      fail("A placeholder in bold parentheses is a position in a list, LIST_{\\small{idx}}, and in " & writtenOf(n) & " " & nm & " is in none.")
  if accs.len == 0: return rt.eval(e, sc)
  var outv: seq[Value]
  var ignored = initTable[string, int]()
  proc combination(rt: Runtime; asg: Asg; reached: seq[Value]; pd: seq[Pend]): Value =
    for (nm, p) in asg:
      if rt.stmtDead(nm, p): return nil
    var ok = true
    for pdn in pd:
      if not rt.pendOk(pdn, asg, sc): ok = false
    if not ok: return nil
    var v: Value
    try:
      var single = e
      while single.kind == nParens: single = single.kids[0]
      v = if accs.len == 1 and single == accs[0]: reached[0]
          else: rt.evalWith(e, accs, reached, asg, sc, maybe = true)
    except PastEndError:
      return nil
    except KindError:
      return nil
    if v.isNil: return nil
    if isNothing(v): return nil
    v
  if n.parTerms and compiledMode and threadBudget > 1:
    var combos: seq[tuple[asg: Asg, reached: seq[Value], pd: seq[Pend]]]
    let collect = proc (asg: Asg; reached: seq[Value]; pd: seq[Pend]) =
      combos.add((asg, reached, pd))
    var collected = true
    try:
      rt.enumerate(accs, sc, ignored, boundAsg(sc, names), collect, blankNames(@[e], sc))
    except CatchableError:
      collected = false
      ignored = initTable[string, int]()
    if not collected: discard
    elif combos.len >= (if n.parFine: 2 else: parRowsMin):
      var vals = newSeq[Value](combos.len)
      if reportParallel:
        stderr.writeLine "PARALLEL: a bold chunk of " & $combos.len & " combinations on " &
          $threadBudget & " threads"
      let failed = parallelIndexed(combos.len, proc (k: int) =
        vals[k] = combination(rt.forTask(), combos[k].asg, combos[k].reached, combos[k].pd))
      for k in failed: vals[k] = combination(rt, combos[k].asg, combos[k].reached, combos[k].pd)
      for v in vals:
        if v != nil: outv.add v
    else:
      for c in combos:
        let v = combination(rt, c.asg, c.reached, c.pd)
        if v != nil: outv.add v
    if collected: return newList(outv)
  let onEach = proc (asg: Asg; reached: seq[Value]; pd: seq[Pend]) =
    let v = combination(rt, asg, reached, pd)
    if v != nil: outv.add(v)
  rt.enumerate(accs, sc, ignored, boundAsg(sc, names), onEach, blankNames(@[e], sc))
  newList(outv)

proc bindingLast(n: Node): bool =
  if n.isNil or n.kind != nAccess or n.steps.len == 0: return false
  let st = n.steps[^1]
  if st.name.len == 0 or st.cons.isNil: return false
  var c = st.cons
  while c != nil and c.kind == nParens: c = c.kids[0]
  if c.isNil or c.kind != nRel or c.rop != roEq or c.kids.len != 2: return false
  proc isMe(x: Node): bool =
    var y = x
    while y != nil and y.kind == nParens: y = y.kids[0]
    y != nil and ((y.kind == nStyled and isPlaceholderStyled(y.style, y.sname) and y.sname == st.name) or
                  (y.kind == nSym and y.sym == st.name))
  (isMe(c.kids[0]) and phNames(c.kids[1]).len == 0) or
    (isMe(c.kids[1]) and phNames(c.kids[0]).len == 0)

proc evalRangeAccess(rt: Runtime; n: Node; sc: Scope): Value =
  let whole = exprText(n)
  let root = listView(rt.eval(n.kids[0], sc))
  proc go(si: int; cur: Value): Value =
    if si >= n.steps.len: return cur
    let st = n.steps[si]
    if st.range:
      var items: seq[Value]
      var reachedAll: bool
      for nxt in rt.runSpots(whole, st, cur, sc, reachedAll): items.add go(si + 1, nxt)
      return newList(items)
    let count = spotCount(cur, st.fam)
    let p = if st.pos != nil: rt.runPos(whole, st.pos, sc, st.fam) else: int(st.lit)
    if p < 1: fail(notPosition(whole & ": " & $p, styleOfFam(st.fam)))
    let nxt = stepInto(cur, st.fam, p)
    if nxt.isNil: failUnreached(runPastEnd(p, count, st.fam) & ": " & whole & ".")
    go(si + 1, nxt)
  go(0, root)

proc hasRange(n: Node): bool =
  for st in n.steps:
    if st.range: return true

proc hasCons(n: Node): bool =
  for st in n.steps:
    if st.cons != nil: return true

proc evalAccess(rt: Runtime; n: Node; sc: Scope): Value =
  var s = sc
  while s != nil:
    for (node, v) in s.subst:
      if node == n: return v
    s = s.parent
  if n.hasRange and namedSteps(n).len == 0 and not n.hasCons: return rt.evalRangeAccess(n, sc)
  rt.prepareStmt(sc)
  let names = namedSteps(n)
  let init = boundAsg(sc, names, ownClock = false)
  var free = false
  for nm in names:
    if lookupAsg(init, nm) == 0: free = true
  var vals: seq[Value]
  var ignored = initTable[string, int]()
  let onEach = proc (asg: Asg; reached: seq[Value]; pd: seq[Pend]) =
    for (nm, p) in asg:
      if rt.stmtDead(nm, p): return
    for pdn in pd:
      if not rt.pendOk(pdn, asg, sc): return
    vals.add(reached[0])
  rt.enumerate(@[n], sc, ignored, init, onEach, blankNames(@[n], sc))
  if free and bindingLast(n):
    if vals.len == 1: return vals[0]
    if vals.len == 0:
      failPastEnd(exprText(n) & " reaches nothing: the list has no position where its condition holds. (Written by " &
          "itself in \\lbrace .. \\rbrace it would be left out; in an expression a value is needed.)")
    failOutput(exprText(n) & " sets its placeholder to one value, so it is one element; here " &
               "it comes to " & $vals.len & " (" & $newList(vals) & ").")
  if free:
    if atomicLoadN(addr n.oneValue, ATOMIC_RELAXED):
      if vals.len == 1: return vals[0]
      failOutput(exprText(n) & " is in arithmetic outside \\lbrace .. \\rbrace and bold parentheses, so it must come to exactly one value; here it comes to " &
                 (if vals.len == 0: "none" else: $vals.len & " (" & $newList(vals) & ")") &
                 ". To work on each value, write it in \\lbrace ... \\rbrace (one value for each position) " &
                 "or \\bold{(} ... \\bold{)} (every combination).")
    return newList(vals)
  if vals.len == 0:
    failPastEnd(exprText(n) & " reaches nothing: its position is past the end of the list, or its condition does " &
        "not hold there. (Written by itself in \\lbrace .. \\rbrace it would be left out; in an expression a value " &
        "is needed.)")
  vals[0]

type PlaceCtx = enum
  pcPlain
  pcArith
  pcCmp
  pcBrace
  pcAgg
  pcStep

proc isBigOperator(n: Node): bool =
  if n.kind in {nSum, nProd, nBigLogic, nBigFold}: return true
  n.kind == nCall and n.fname in ["\\min", "\\max"]

proc subscriptedBrace(a: Node): bool =
  var r = a.kids[0]
  while r != nil and r.kind == nParens: r = r.kids[0]
  r != nil and r.kind in {nBrace, nBold}

proc placementError(n: Node; ctx: PlaceCtx): string =
  if n.isNil: return ""
  template sub(x: Node; c: PlaceCtx) =
    let e = placementError(x, c)
    if e.len > 0: return e
  case n.kind
  of nBrace:
    for k in n.slots: sub(k, pcBrace)
    for g in n.given: sub(g, pcBrace)
  of nBold:
    for k in n.kids: sub(k, pcBrace)
  of nGraphSet:
    for k in n.kids: sub(k, if ctx in {pcArith, pcCmp}: pcPlain else: ctx)
  of nAccess:
    if n.hasNamedStep and ctx in {pcArith, pcCmp} and not subscriptedBrace(n):
      if n.steps[^1].name.len > 0 and not bindingLast(n):
        var names: seq[string]
        for st in n.steps:
          if st.name.len > 0: names.add "\\" & styleOfFam(st.fam) & "{" & st.name & "}"
        let pinned = if n.steps[^1].cons != nil: " It is one element only where its position is set to one number " &
            "(\\small{idx} = 3)." else: ""
        let spots = if n.steps[^1].cons != nil: "every position its condition allows"
                    else: "every position " & names[^1] & " may be"
        if ctx == pcCmp:
          return exprText(n) & " is compared outside \\lbrace .. \\rbrace and bold parentheses, where " & names.join(", " &
              "") & " does not go through the positions one at a time, so it is a list, of the elements at " & spots &
            ", not one element. To compare each element, write the comparison in \\lbrace ... " &
            "\\rbrace (one value for each position) or after its \\mid; as a statement about the " &
            "list itself, true or false, write it in square brackets, [" & exprText(n) &
            " > 1]." & pinned
        return exprText(n) & " is in arithmetic outside \\lbrace .. \\rbrace and bold parentheses, where " & names.join(", " &
            "") & " does not go through the positions one at a time, so it is a list, of the elements at " & spots &
          ", not one element. To work on each element, write it in \\lbrace ... \\rbrace (one value for each position) or \\bold{(} ... \\bold{)} " &
          "(every combination); to add whole lists, add the lists themselves (LIST + " &
          "LIST)." & pinned
      atomicStoreN(addr n.oneValue, true, ATOMIC_RELAXED)
    sub(n.kids[0], if ctx in {pcArith, pcCmp}: pcPlain else: ctx)
    for st in n.steps:
      sub(st.pos, pcStep)
      sub(st.cons, pcStep)
  of nStyled:
    if isPlaceholderStyled(n.style, n.sname) and ctx notin {pcAgg, pcStep}:
      return aloneText("\\" & n.style & "{" & n.sname & "}")
  of nSym:
    if isFamWord(n.sym, "idx") and ctx notin {pcAgg, pcStep}:
      return aloneText(n.sym)
  of nSum, nProd, nBigLogic, nBigFold:
    for k in n.kids: sub(k, pcAgg)
  of nCall:
    let c = if isBigOperator(n): pcAgg elif ctx == pcArith: pcPlain else: ctx
    for k in n.kids: sub(k, c)
    sub(n.power, c)
    sub(n.base, c)
    sub(n.times, pcPlain)
  of nBin, nNeg, nFrac, nSqrt, nRoot, nAbs, nFact, nFloor, nCeil, nRound, nBinom:
    let c = if ctx == pcPlain: pcArith else: ctx
    for k in n.kids: sub(k, c)
  of nParens:
    for k in n.kids: sub(k, ctx)
  of nRel:
    if n.rop in {roEq, roNe, roLt, roGt, roLe, roGe} and ctx == pcPlain and not n.inBrackets:
      for k in n.kids: sub(k, pcCmp)
    else:
      let c = if ctx in {pcArith, pcCmp}: pcPlain else: ctx
      for k in n.kids: sub(k, c)
  of nWhen:
    sub(n.kids[0], if ctx in {pcBrace, pcAgg, pcStep}: pcStep
                   elif ctx == pcArith: pcPlain else: ctx)
    sub(n.kids[1], ctx)
  else:
    let c = if ctx == pcArith: pcPlain else: ctx
    for k in n.kids: sub(k, c)
  ""

proc checkPlacement(root: Node) =
  let e = placementError(root, pcPlain)
  if e.len > 0: fail(e)

proc floatingSpots(rt: Runtime; name, style: string; sc: Scope): Value =
  rt.prepareStmt(sc)
  let ctx = rt.stmt
  if ctx.isNil or not ctx.limits or name notin ctx.allowed:
    fail(aloneText("\\" & style & "{" & (if name.startsWith("number("): name["number(".len .. ^2] else: name) & "}"))
  var ps: seq[int]
  for p in ctx.allowed[name]:
    if not rt.stmtDead(name, p): ps.add p
  for i in 1 ..< ps.len:
    var j = i
    while j > 0 and ps[j - 1] > ps[j]:
      swap(ps[j - 1], ps[j])
      dec j
  var vs: seq[Value]
  for p in ps: vs.add newInt(int64(p))
  newList(vs)
