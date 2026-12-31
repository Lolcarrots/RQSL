import std/[json, sets, tables, strutils, algorithm, sequtils]

type
  GraphResult* = object
    order*: seq[int]
    unused*: seq[int]
    deps*: seq[seq[int]]
    defines*: seq[seq[string]]
    error*: string

proc styledText(style, name: string): string = "\\" & style & "{" & name & "}"

proc varName(j: JsonNode): string =
  if j.isNil or j.kind != JObject: return ""
  case j{"_type"}.getStr
  of "Symbol": j{"name"}.getStr
  of "StyledVar": styledText(j{"style"}.getStr, j{"name"}.getStr)
  else: ""

proc primeBase(name: string): string =
  if name.endsWith("'"):
    let b = name.strip(leading = false, chars = {'\''})
    if b.len > 0: return b
  name

const placeholderStyles = ["small", "underparen", "underbrack", "overbrack", "underbrace"]

proc hasPlaceholder(j: JsonNode): bool =
  if j.isNil: return false
  case j.kind
  of JObject:
    if j{"_type"}.getStr == "StyledVar" and j{"style"}.getStr in placeholderStyles: return true
    for k, v in j.pairs:
      if k != "_type" and hasPlaceholder(v): return true
  of JArray:
    for v in j.elems:
      if hasPlaceholder(v): return true
  else: discard
  false

proc collectRefs(j: JsonNode; acc: var seq[string])

proc collectFields(j: JsonNode; acc: var seq[string]; keys: openArray[string]) =
  for k in keys: collectRefs(j{k}, acc)

proc collectRefs(j: JsonNode; acc: var seq[string]) =
  if j.isNil: return
  case j.kind
  of JArray:
    for e in j.elems: collectRefs(e, acc)
  of JObject:
    let t = j{"_type"}.getStr
    case t
    of "Symbol":
      let n = j{"name"}.getStr
      if not n.startsWith("\\texttt{"): acc.add n
    of "StyledVar": acc.add varName(j)
    of "Number", "StringLiteral", "Operatorname", "Boolean", "Bullet": discard
    of "FuncCall":
      acc.add primeBase(j{"name"}.getStr)
      collectFields(j, acc, ["args", "power", "base", "times"])
    of "IndexAccess", "NodeAccess", "EdgeAccess", "WeightAccess", "SpawnAccess":
      collectRefs(j{"base"}, acc)
      let key = j{(case t
                   of "IndexAccess": "index"
                   of "NodeAccess": "node"
                   of "EdgeAccess": "edge"
                   of "SpawnAccess": "spawn"
                   else: "weight")}
      if hasPlaceholder(key) or
         (key != nil and key.kind == JObject and key{"_type"}.getStr in ["PositionRange", "PositionRuns"]):
        collectRefs(key, acc)
      let c = j{"constraint"}
      collectRefs(c, acc)
    of "Subscript":
      let b = j{"base"}
      let s = j{"subscript"}
      collectRefs(b, acc)
      if s != nil and s.kind == JObject:
        let st = s{"_type"}.getStr
        if st == "StyledVar" and s{"style"}.getStr in placeholderStyles: return
        if st == "RelOp" and s{"op"}.getStr == "\\in" and s{"left"}{"_type"}.getStr == "StyledVar":
          let r = s{"right"}
          if r != nil and r.kind == JObject and r{"_type"}.getStr == "Set":
            let es = r{"elements"}
            if es != nil and es.kind == JArray and es.len == 1 and es[0].kind == JObject and
               es[0]{"_type"}.getStr == "Conditional":
              collectRefs(es[0]{"given"}, acc)
              return
      collectRefs(s, acc)
    of "Sum", "Product", "BigOp": collectFields(j, acc, ["lower", "upper"])
    of "Norm": collectRefs(j{"expr"}, acc)
    else:
      for k, v in j.pairs:
        if k != "_type" and v.kind in {JObject, JArray}: collectRefs(v, acc)
  else: discard

proc refsOf(j: JsonNode): seq[string] = collectRefs(j, result)

type Kind = enum
  kVar, kFunc, kSystem, kDescribe, kTokens, kData, kOutput

proc kindOf(s: JsonNode): Kind =
  case s{"_type"}.getStr
  of "VarDef": kVar
  of "FuncDef": kFunc
  of "SystemDef": kSystem
  of "DescribeStmt": kDescribe
  of "TokenDef": kTokens
  of "DataStmt": kData
  else: kOutput

proc isDef(k: Kind): bool = k in {kVar, kFunc, kSystem}

proc defName(s: JsonNode): string = s{"name"}.getStr

proc isTemplate(s: JsonNode): bool = s{"var_type"}.getStr == "template"

proc defUses(s: JsonNode): seq[string] =
  case kindOf(s)
  of kVar:
    result = refsOf(s{"value"})
  of kFunc:
    let params = toHashSet(refsOf(s{"parameters"}))
    for r in refsOf(s{"body"}):
      if r notin params: result.add r
  of kSystem:
    for h in s{"header"}.getElems:
      collectRefs(h{"labels"}, result)
    for row in s{"rows"}.getElems:
      collectRefs(row{"target"}, result)
      collectRefs(row{"rate"}, result)
  else: discard

proc describeRefs(s: JsonNode): seq[string] =
  refsOf(s{"trait"})

proc ruleTargets(t: JsonNode; acc: var seq[string]) =
  if t.isNil: return
  case t.kind
  of JObject:
    if t{"_type"}.getStr == "RelOp" and t{"op"}.getStr in ["\\in", "\\notin", "\\neq"]:
      let l = t{"left"}
      if varName(l).len > 0:
        let rs = refsOf(l)
        if rs.len > 0: acc.add rs[0]
      return
    for k, v in t.pairs:
      if k != "_type": ruleTargets(v, acc)
  of JArray:
    for v in t.elems: ruleTargets(v, acc)
  else: discard

proc contextLinks(t: JsonNode; acc: var seq[(string, string)]) =
  if t.isNil: return
  case t.kind
  of JObject:
    if t{"_type"}.getStr == "RelOp" and t{"op"}.getStr == "\\in":
      let (x, y) = (t{"left"}, t{"right"})
      if varName(x).len > 0 and varName(y).len > 0 and
         not (y{"_type"}.getStr == "StyledVar" and y{"style"}.getStr == "textsf"):
        let (rx, ry) = (refsOf(x), refsOf(y))
        acc.add ((if rx.len > 0: rx[0] else: ""), (if ry.len > 0: ry[0] else: ""))
    for k, v in t.pairs:
      if k != "_type": contextLinks(v, acc)
  of JArray:
    for v in t.elems: contextLinks(v, acc)
  else: discard

proc dataFileNames(f: string): seq[string] =
  let slashed = f.replace('\\', '/')
  let baseExt = if '/' in slashed: slashed.rsplit('/', 1)[1] else: slashed
  let base = if '.' in baseExt.strip(trailing = false, chars = {'.'}): baseExt.rsplit('.', 1)[0]
             else: baseExt
  let nospace = f.replace(" ", "")
  @[baseExt, base, "\\textit{" & baseExt & "}", "\\textit{" & baseExt.replace("_", "\\_") & "}",
    f, "\\textit{" & f & "}", nospace, "\\textit{" & nospace & "}"]

proc isRead(op: string): bool = op.startsWith("read_")

proc findCycle(deps: seq[seq[int]]): seq[int] =
  var color = newSeq[int](deps.len)
  for root in 0 ..< deps.len:
    if color[root] != 0: continue
    var stack: seq[(int, int)] = @[(root, 0)]
    var path = @[root]
    color[root] = 1
    while stack.len > 0:
      let (node, k) = stack[^1]
      let ds = deps[node]
      if k >= ds.len:
        discard stack.pop()
        discard path.pop()
        color[node] = 2
        continue
      stack[^1] = (node, k + 1)
      let nxt = ds[k]
      if color[nxt] == 1:
        return path[path.find(nxt) .. ^1]
      elif color[nxt] == 0:
        color[nxt] = 1
        stack.add (nxt, 0)
        path.add nxt
  @[]

proc circleText(steps: seq[string]): string =
  "These use one another in a circle, so none of them can be worked out first: " & steps.join("; ") & "."

proc liveAndSorted(stmts: seq[JsonNode]; res: var GraphResult) =
  var defIdx: seq[int]
  var names = initHashSet[string]()
  for i, s in stmts:
    if isDef(kindOf(s)):
      defIdx.add i
      names.incl defName(s)
  var depmap = initTable[string, seq[string]]()
  for i in defIdx:
    let s = stmts[i]
    var ds: seq[string]
    for r in defUses(s):
      if r in names and r notin ds: ds.add r
    ds.sort(system.cmp[string])
    if defName(s) notin depmap: depmap[defName(s)] = ds
  var defs: seq[string]
  for i in defIdx: defs.add defName(stmts[i])
  let circle = findCycle(defs.mapIt(depmap[it].mapIt(defs.find(it))))
  if circle.len > 0:
    var steps: seq[string]
    for k, a in circle: steps.add defs[a] & " uses " & defs[circle[(k + 1) mod circle.len]]
    res.error = circleText(steps)
    return
  var live = initHashSet[string]()
  var frontier: seq[string]
  proc seed(n: string) =
    if n notin live:
      live.incl n
      frontier.add n
  for s in stmts:
    case kindOf(s)
    of kOutput:
      for r in refsOf(s{"expressions"}): seed(r)
    of kData:
      if not isRead(s{"operation"}.getStr): seed(s{"name"}.getStr)
    of kDescribe:
      for r in describeRefs(s): seed(r)
    else: discard
  while frontier.len > 0:
    let n = frontier[0]
    frontier.delete(0)
    for d in depmap.getOrDefault(n):
      seed(d)
  var liveDefs: seq[int]
  for i in defIdx:
    if defName(stmts[i]) in live: liveDefs.add i
    else: res.unused.add i
  proc depsOf(i: int): seq[string] = depmap.getOrDefault(defName(stmts[i]))
  var queue: seq[int]
  var remaining: seq[int]
  for i in liveDefs:
    if depsOf(i).len == 0: queue.add i
  let sourceNames = block:
    var h = initHashSet[string]()
    for i in queue: h.incl defName(stmts[i])
    h
  for i in liveDefs:
    if defName(stmts[i]) notin sourceNames: remaining.add i
  var done = initHashSet[string]()
  var acc: seq[int]
  while true:
    if queue.len == 0: break
    let x = queue[0]
    queue.delete(0)
    let pname = defName(stmts[x])
    var ready, waiting: seq[int]
    for r in remaining:
      var ok = true
      for d in depsOf(r):
        if d != pname and d notin done:
          ok = false
          break
      if ok: ready.add r else: waiting.add r
    queue.add ready
    remaining = waiting
    acc.add x
    done.incl pname
  res.order = acc
  for i, s in stmts:
    if not isDef(kindOf(s)): res.order.add i

proc statementGraph*(all: seq[JsonNode]): GraphResult =
  liveAndSorted(all, result)
  if result.error.len > 0: return
  var stmts: seq[JsonNode]
  for i in result.order: stmts.add all[i]
  let n = stmts.len
  var kinds = newSeq[Kind](n)
  var defines = newSeq[seq[string]](n)
  var uses = newSeq[HashSet[string]](n)
  for i, s in stmts:
    let k = kindOf(s)
    kinds[i] = k
    var d, u: seq[string]
    case k
    of kVar, kFunc, kSystem:
      d = @[defName(s)]
      u = defUses(s)
    of kDescribe:
      d = @[s{"name"}.getStr]
      ruleTargets(s{"trait"}, d)
      u = describeRefs(s)
    of kTokens:
      for nm in s{"names"}.getElems: d.add nm.getStr
    of kData:
      let op = s{"operation"}.getStr
      if isRead(op): d = dataFileNames(s{"file"}.getStr)
      else: u = @[s{"name"}.getStr]
    of kOutput:
      u = refsOf(s{"expressions"})
    var seen = initHashSet[string]()
    for x in d:
      if x notin seen:
        seen.incl x
        defines[i].add x
    for x in u:
      if x notin seen: uses[i].incl x
  var definers = initTable[string, seq[int]]()
  for i in 0 ..< n:
    for nm in defines[i]: definers.mgetOrPut(nm, @[]).add i
  proc madeBy(names: HashSet[string]): HashSet[int] =
    for nm in names:
      for j in definers.getOrDefault(nm): result.incl j
  var templ = newSeq[bool](n)
  var later = newSeq[bool](n)
  var plainDef = newSeq[bool](n)
  for i in 0 ..< n:
    templ[i] = kinds[i] == kVar and isTemplate(stmts[i])
    later[i] = kinds[i] in {kFunc, kDescribe} or templ[i]
    plainDef[i] = kinds[i] == kVar and not templ[i]
  var make = newSeq[HashSet[int]](n)
  var reach = newSeq[HashSet[int]](n)
  for i in 0 ..< n:
    var whom = madeBy(uses[i])
    whom.excl i
    if not later[i]:
      make[i] = whom
      continue
    if templ[i]:
      let body = stmts[i]{"value"}
      var now: seq[string]
      if body != nil and body.kind == JObject and body{"_type"}.getStr == "Tuple":
        for e in body{"elements"}.getElems:
          let et = e{"_type"}.getStr
          if et notin ["Symbol", "StyledVar", "StringLiteral"]: collectRefs(e, now)
      make[i] = madeBy(toHashSet(now))
      make[i].excl i
    elif kinds[i] == kDescribe:
      for j in whom:
        if plainDef[j] or kinds[j] in {kDescribe, kTokens, kFunc}: make[i].incl j
      for nm in defines[i]:
        for j in definers.getOrDefault(nm):
          if j != i and kinds[j] in {kTokens, kDescribe}: whom.incl j
    reach[i] = whom - make[i]
  var readsOf = initOrderedTable[string, seq[int]]()
  var writesOf = initOrderedTable[string, seq[int]]()
  for i in 0 ..< n:
    let s = stmts[i]
    if kinds[i] == kData:
      let op = s{"operation"}.getStr
      if isRead(op): readsOf.mgetOrPut(s{"file"}.getStr, @[]).add i
      else: writesOf.mgetOrPut(s{"file"}.getStr, @[]).add i
  for f, ws in writesOf.pairs:
    if ws.len > 1:
      result.error = "The program writes the file \"" & f & "\" " & $ws.len & " times: which content " &
        "it ends with would depend on which comes last, and a program means the same in whatever order its parts " &
            "are written. Write each file once."
      return
    for w in ws:
      for r in readsOf.getOrDefault(f): make[w].incl r
  var tokens = initHashSet[string]()
  for i in 0 ..< n:
    if kinds[i] in {kTokens, kDescribe}:
      for nm in defines[i]: tokens.incl nm
  for i in 0 ..< n:
    if kinds[i] != kDescribe: continue
    var links: seq[(string, string)]
    let t = stmts[i]{"trait"}
    if t != nil and t.kind == JObject and t{"_type"}.getStr == "RelOp" and t{"op"}.getStr == "\\in":
      let r = t{"right"}
      if r != nil and r.kind == JObject and
         r{"_type"}.getStr notin ["IndexAccess", "MultiAccess", "NodeAccess", "EdgeAccess",
                                  "WeightAccess", "SpawnAccess", "Subscript"]:
        contextLinks(r, links)
    else:
      contextLinks(t, links)
    for (tok, ctx) in links:
      if ctx notin tokens: continue
      var other = false
      for j in definers.getOrDefault(ctx):
        if kinds[j] notin {kTokens, kDescribe}: other = true
      if other: continue
      for j in 0 ..< n:
        if j != i and kinds[j] == kVar and tok in uses[j]: reach[i].incl j
  var deps = newSeq[seq[int]](n)
  for i in 0 ..< n:
    var d = make[i]
    if not later[i] or kinds[i] == kDescribe:
      var todo: seq[int]
      for j in d:
        if later[j] and (not later[i] or kinds[j] == kFunc): todo.add j
      var seen = toHashSet(todo)
      while todo.len > 0:
        let j = todo.pop()
        for k in reach[j] + make[j]:
          if k != i: d.incl k
          if later[k] and k notin seen:
            seen.incl k
            todo.add k
    var ds = toSeq(d)
    ds.sort()
    deps[i] = ds
  let cyc = findCycle(deps)
  if cyc.len > 0:
    var steps: seq[string]
    for k, a in cyc:
      let b = cyc[(k + 1) mod cyc.len]
      var via: seq[string]
      for nm in uses[a]:
        if nm in defines[b]: via.add nm
      via.sort(system.cmp[string])
      steps.add defines[a][0] & " uses " & (if via.len > 0: via.join(", ") else: defines[b][0])
    result.error = circleText(steps)
    return
  result.deps = deps
  result.defines = defines
