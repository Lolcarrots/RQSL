proc undirectedEdge(relOp: string): bool =
  relOp == "\\leftrightarrow"

proc valueKey(v: Value; uniq: var int): string

proc joinKey(e: GEdge): string =
  let turned = undirectedEdge(e.relOp) and e.tgt < e.src
  (if turned: e.tgt & "\x1e" & e.src else: e.src & "\x1e" & e.tgt) & "\x1e" & e.relOp

proc edgeKey(e: GEdge): string =
  var uniq = 0
  joinKey(e) & "\x1e" & valueKey(e.weight, uniq)

proc valueKey(v: Value; uniq: var int): string =
  if v.isNil: return "0"
  case v.kind
  of vkInt, vkFloat: "n" & numKey(v)
  of vkBool: "b" & $v.b
  of vkStr: "s" & $v.s.len & ":" & v.s
  of vkNone: "0"
  of vkType: "t" & v.typeName
  of vkList:
    var k = "["
    for i, it in v.items:
      if i > 0: k.add ','
      k.add valueKey(it, uniq)
    k.add ']'
    k
  of vkGraph:
    var es = v.edges.map(edgeKey)
    es.sort()
    "g" & es.join("\x1d")
  of vkDist, vkNumSet: "d" & $v
  of vkToken:
    inc uniq
    "u" & $uniq

proc nodeBase(v: Value): string =
  let k = case v.kind
          of vkToken: "k" & v.tok
          of vkList: "[" & v.items.map(nodeBase).join & "]"
          else:
            var uniq = 0
            valueKey(v, uniq)
  $k.len & ":" & k

proc setSide(v: Value; what, side: string; takes = "takes two lists or two graphs"): seq[Value] =
  if v.isList: return v.items
  if v.single: return @[unflag(v)]
  fail(what & " " & takes & "; its " & side & " side is " & kindText(v) & ".")

proc keysOf(xs: seq[Value]; uniq: var int): HashSet[string] =
  for x in xs: result.incl valueKey(x, uniq)

proc graphOf(edges: seq[GEdge]; directed: bool): Value =
  for a in edges:
    if a.relOp != notConnected: continue
    for b in edges:
      if b.relOp == notConnected: continue
      if (b.src == a.src and b.tgt == a.tgt) or
         (undirectedEdge(b.relOp) and b.src == a.tgt and b.tgt == a.src):
        fail("The graph would say there is no edge from " & a.srcNode.shown & " to " &
             a.tgtNode.shown & ", and make one.")
  Value(kind: vkGraph, edges: edges, directed: directed)

proc graphSetOp(op: BinOp; l, r: Value): Value =
  case op
  of boCup:
    var seen = initTable[string, int]()
    var edges: seq[GEdge]
    for e in l.edges & r.edges:
      let k = joinKey(e)
      if k in seen:
        let w = edges[seen[k]].weight
        if not sameValue(w, e.weight):
          fail("\\cup: from " & e.srcNode.shown & " to " & e.tgtNode.shown & " (" & e.relOp & ") the weight is " & $w & " " &
              "in one graph and " & $e.weight & " in the other, so which one the joined graph has is not clear.")
        continue
      seen[k] = edges.len
      edges.add e
    graphOf(edges, l.directed or r.directed)
  of boUplus:
    var taken = initHashSet[string]()
    for e in l.edges & r.edges:
      taken.incl e.src
      taken.incl e.tgt
    var leftKeys = initHashSet[string]()
    for e in l.edges:
      leftKeys.incl e.src
      leftKeys.incl e.tgt
    var renamed = initTable[string, string]()
    proc apart(k: string): string =
      if k notin leftKeys: return k
      if k in renamed: return renamed[k]
      var n = 1
      while k & nodeIdSep & "d" & $n in taken: inc n
      let nk = k & nodeIdSep & "d" & $n
      taken.incl nk
      renamed[k] = nk
      nk
    var edges = l.edges
    for e in r.edges:
      var e2 = e
      e2.src = apart(e.src)
      e2.tgt = apart(e.tgt)
      edges.add e2
    graphOf(edges, l.directed or r.directed)
  of boCap, boSqcap, boSetminus:
    var right = initHashSet[string]()
    for e in r.edges: right.incl edgeKey(e)
    var edges: seq[GEdge]
    for e in l.edges:
      if (edgeKey(e) in right) == (op != boSetminus): edges.add e
    graphOf(edges, if op == boSetminus: l.directed else: l.directed or r.directed)
  else: nil

proc setOp(op: BinOp; l, r: Value): Value =
  let what = $op
  if l.kind == vkGraph and r.kind == vkGraph: return graphSetOp(op, l, r)
  if op == boSqcap and l.isNumeric and r.isNumeric and not l.single and not r.single:
    let c = cmpNum(l, r)
    let best = if c <= 0: l else: r
    if (l.kind == vkFloat or r.kind == vkFloat) and best.kind == vkInt:
      return newFloat(fOf(best))
    return best
  if l.kind == vkGraph or r.kind == vkGraph:
    let (other, side) = if l.kind == vkGraph: (r, "right") else: (l, "left")
    fail(what & " takes two lists or two graphs; one side is a graph, and the " & side &
         " side is " & kindText(other) & ".")
  let a = setSide(l, what, "left")
  let b = setSide(r, what, "right")
  var uniq = 0
  var res: seq[Value]
  case op
  of boCup:
    var seen = initHashSet[string]()
    for x in a & b:
      let k = valueKey(x, uniq)
      if k notin seen:
        seen.incl k
        res.add x
  of boUplus: res = a & b
  of boCap, boSqcap, boSetminus:
    let right = keysOf(b, uniq)
    for x in a:
      if (valueKey(x, uniq) in right) == (op != boSetminus): res.add x
  else: discard
  newList(res)

proc subsetRel(op: RelOp; l, r: Value): bool =
  let what = $op
  const takes = "compares two lists or two graphs"
  var lk, rk: HashSet[string]
  if l.kind == vkGraph and r.kind == vkGraph:
    lk = l.edges.map(edgeKey).toHashSet
    rk = r.edges.map(edgeKey).toHashSet
  elif l.kind == vkGraph or r.kind == vkGraph:
    fail(what & " " & takes & "; only its " & (if l.kind == vkGraph: "left" else: "right") & " side is a graph.")
  else:
    var uniq = 0
    lk = keysOf(setSide(l, what, "left", takes), uniq)
    rk = keysOf(setSide(r, what, "right", takes), uniq)
  let (sk, bk) = if op in {roSubset, roSubsetEq}: (lk, rk) else: (rk, lk)
  if not (sk <= bk): return false
  if op in {roSubset, roSupset}: return bk.len > sk.len
  true

const setOps* = {boCup, boCap, boUplus, boSetminus, boSqcap}
