type PathStep = tuple[frm, to: string; e: int]

proc graphNodeOf(rt: Runtime; x: Node; sc: Scope; g: Value; gText, what, tail: string): string =
  var keys: seq[string]
  for e in g.edges:
    if e.src notin keys: keys.add e.src
    if e.tgt notin keys: keys.add e.tgt
  if x.kind == nNodeId:
    let (k, _) = rt.graphNode(x, sc)
    var hits: seq[string]
    for key in keys:
      if key == k or key.startsWith(k & nodeIdSep): hits.add key
    if hits.len == 0:
      fail(what & ": " & writtenOf(x) & " is not a node of " & gText & "" & tail & ".")
    if hits.len > 1:
      fail(what & ": " & writtenOf(x) & " is " & $hits.len & " nodes of " & gText & " (\\uplus " &
           "keeps the nodes of its two sides apart; \\cup joins those with the same value and " &
           "ID): which one is meant is not clear" & tail & ".")
    return hits[0]
  let base = nodeBase(rt.nodeOf(x, sc))
  var found: seq[string]
  for k in keys:
    if k.startsWith(base) and k notin found: found.add k
  if found.len == 0:
    fail(what & ": " & writtenOf(x) & " is not a node of " & gText & "" & tail & ".")
  if found.len > 1:
    fail(what & ": " & writtenOf(x) & " is " & $found.len & " nodes of " & gText &
         " (a node written without an ID is a new node each time; to use one node again, write it as " &
             "\\overparen{NAME \\colon ID}): which one the path starts or turns at is not clear" & tail & ".")
  found[0]

proc nodeAt(g: Value; key: string): GNode =
  for e in g.edges:
    if e.src == key: return e.srcNode
    if e.tgt == key: return e.tgtNode

proc nodeShown(g: Value; key: string): string = g.nodeAt(key).shown

proc leastPath(g: Value; s, t: string; gText, what, tail: string): seq[PathStep] =
  var steps: seq[PathStep]
  var wq = newSeq[Q](g.edges.len)
  var positive = true
  for i, e in g.edges:
    if e.relOp == notConnected: continue
    let w = e.weight
    if w.kind notin {vkInt, vkFloat} or not finiteNum(w):
      fail(what & ": from " & e.srcNode.shown & " to " & e.tgtNode.shown & " in " & gText & " the weight is " & $w & ", " &
          "not a finite number" & tail & ".")
    wq[i] = qOf(w)
    if cmpQ(wq[i], qzero()) <= 0: positive = false
    steps.add (e.src, e.tgt, i)
    if undirectedOp(e.relOp): steps.add (e.tgt, e.src, i)
  var found = false
  var best: Q
  var count = 0
  if positive:
    var dist = initTable[string, Q]()
    var cnt = initTable[string, int]()
    var pred = initTable[string, int]()
    var done = initHashSet[string]()
    dist[s] = qzero()
    cnt[s] = 1
    while true:
      var u = ""
      for k, d in dist:
        if k in done: continue
        if u.len == 0 or cmpQ(d, dist[u]) < 0 or (cmpQ(d, dist[u]) == 0 and k < u): u = k
      if u.len == 0 or u == t: break
      done.incl u
      for i, st in steps:
        if st.frm != u or st.to in done: continue
        let nd = dist[u] + wq[st.e]
        if not dist.hasKey(st.to) or cmpQ(nd, dist[st.to]) < 0:
          dist[st.to] = nd
          cnt[st.to] = cnt[u]
          pred[st.to] = i
        elif cmpQ(nd, dist[st.to]) == 0:
          cnt[st.to] = min(2, cnt[st.to] + cnt[u])
    if dist.hasKey(t):
      found = true
      best = dist[t]
      count = cnt[t]
      var cur = t
      while cur != s:
        let st = steps[pred[cur]]
        result.insert(st, 0)
        cur = st.frm
  else:
    var negLeft = qzero()
    for i, e in g.edges:
      if e.relOp != notConnected and cmpQ(wq[i], qzero()) < 0: negLeft = negLeft + wq[i]
    var reaches = initHashSet[string]()
    reaches.incl t
    var grew = true
    while grew:
      grew = false
      for st in steps:
        if st.to in reaches and st.frm notin reaches:
          reaches.incl st.frm
          grew = true
    var onPath = initHashSet[string]()
    var path, bestPath: seq[PathStep]
    var tried = 0
    proc go(u: string; w, neg: Q) =
      if u == t:
        let k = if found: cmpQ(w, best) else: -1
        if k < 0:
          found = true
          best = w
          count = 1
          bestPath = path
        elif k == 0:
          count = min(2, count + 1)
        return
      for st in steps:
        if st.frm != u or st.to in onPath or st.to notin reaches: continue
        inc tried
        if tried > 1_000_000:
          fail(what & ": the path of least weight from " & g.nodeShown(s) & " to " &
               g.nodeShown(t) & " in " & gText & " cannot be decided: with weights of 0 " &
               "or below, more paths than can be tried" & tail & ".")
        let w2 = w + wq[st.e]
        let neg2 = if cmpQ(wq[st.e], qzero()) < 0: neg - wq[st.e] else: neg
        if found:
          let k = cmpQ(w2 + neg2, best)
          if k > 0 or (k == 0 and count >= 2): continue
        onPath.incl st.to
        path.add st
        go(st.to, w2, neg2)
        discard path.pop()
        onPath.excl st.to
    onPath.incl s
    if s in reaches: go(s, qzero(), negLeft)
    result = bestPath
  if not found:
    fail(what & ": there is no path from " & g.nodeShown(s) & " to " & g.nodeShown(t) &
         " in " & gText & "" & tail & ".")
  if count > 1:
    fail(what & ": from " & g.nodeShown(s) & " to " & g.nodeShown(t) & " there is more " &
         "than one path of the least weight, " & $qFloat(best) & ", in " & gText &
         ": which one it takes is not clear" & tail & ".")

proc graphPath(rt: Runtime; aN, bN, gN: Node; round: bool; sc: Scope; what, tail: string): (Value, seq[PathStep]) =
  let g = rt.eval(gN, sc)
  let gText = writtenOf(gN)
  if g.kind != vkGraph:
    fail(what & ": " & gText & " is " & kindText(g) & ", not a graph: a path is in a graph" & tail & ".")
  let a = rt.graphNodeOf(aN, sc, g, gText, what, tail)
  let b = rt.graphNodeOf(bN, sc, g, gText, what, tail)
  if a == b:
    fail(what & ": " & (if round: "(A \\looparrowleft B) needs two different nodes, out to one and back"
                         else: "(A \\leadsto B) needs two different nodes") & "" & tail & ".")
  var steps = leastPath(g, a, b, gText, what, tail)
  if round: steps = steps & leastPath(g, b, a, gText, what, tail)
  var edges: seq[GEdge]
  var directed = false
  for st in steps:
    edges.add g.edges[st.e]
    if not undirectedOp(g.edges[st.e].relOp): directed = true
  (Value(kind: vkGraph, edges: edges, directed: directed), steps)

proc evalPath(rt: Runtime; n: Node; sc: Scope): Value =
  rt.graphPath(n.kids[0], n.kids[1], n.kids[2], n.pathRound, sc, writtenOf(n), "")[0]

proc neighborsOf(rt: Runtime; n: Node; args: seq[Value]; sc: Scope): Value =
  let what = writtenOf(n)
  let g = args[0]
  if g.kind != vkGraph:
    fail(what & ": " & writtenOf(n.kids[0]) & " is " & kindText(g) & ", not a graph.")
  let v = rt.graphNodeOf(n.kids[1], sc, g, writtenOf(n.kids[0]), what, "")
  var seen: seq[string]
  var res: seq[Value]
  proc add(k: string; node: GNode) =
    if k notin seen:
      seen.add k
      res.add node.value
  for e in g.edges:
    if e.relOp == notConnected: continue
    if e.src == v: add(e.tgt, e.tgtNode)
    elif e.tgt == v and undirectedOp(e.relOp): add(e.src, e.srcNode)
  newList(res)
