import std/[tables, json, strutils, options, math, sets]
import values, chars, traits, matching

type
  EvalRec* = ref object
    caps*, after*, acts*: seq[Value]

  EvalHooks* = object
    evalAction*: proc (ast: JsonNode; caps: seq[(string, Value)]): Value
    evalOnce*: proc (ast: JsonNode; caps: seq[(string, Value)]): Value
    rec*: EvalRec

proc collectJsonNames(node: JsonNode; names: var seq[string]) =
  if node.isNil: return
  if node.kind == JArray:
    for child in node: collectJsonNames(child, names)
    return
  if node.kind != JObject: return
  let n = extractJsonName(node)
  if n != "" and n notin names: names.add n
  for key, child in node.pairs:
    if key == "_type" or key == "op" or key == "style": continue
    if child.kind == JArray:
      for item in child: collectJsonNames(item, names)
    elif child.kind == JObject:
      collectJsonNames(child, names)

proc collectReverseActions(node: JsonNode; names: var seq[string]) =
  if node.isNil: return
  if node.kind == JArray:
    for child in node: collectReverseActions(child, names)
    return
  if node.kind != JObject: return
  if node.getOrDefault("_type").getStr == "RevScanDir" and node.hasKey("expr"):
    let inner = extractJsonName(node["expr"])
    if inner != "" and inner notin names: names.add inner
  for key, child in node.pairs:
    if key == "_type": continue
    if child.kind in {JArray, JObject}: collectReverseActions(child, names)

proc precElementName(n: JsonNode): string =
  if n.isNil or n.kind != JObject: return ""
  let t = n.getOrDefault("_type").getStr
  if t == "Parens": return precElementName(n.getOrDefault("expr"))
  if t == "RevScanDir": return precElementName(n.getOrDefault("expr"))
  if t == "RelOp" and n.getOrDefault("op").getStr == "\\rightarrowtriangle":
    return precElementName(n.getOrDefault("left"))
  extractJsonName(n)

proc isChainRel(j: JsonNode): bool =
  j != nil and j.kind == JObject and j{"_type"}.getStr == "RelOp" and
    j{"op"}.getStr == "\\rightarrowtriangle"

proc isOrderRow*(j: JsonNode): bool =
  if j.isNil or j.kind != JObject or j{"_type"}.getStr != "RelOp": return false
  j{"op"}.getStr == "\\prec" or (isChainRel(j) and j{"in_parens"}.getBool)

proc orderElements*(row: JsonNode): seq[JsonNode] =
  if row{"_type"}.getStr == "RelOp" and row{"op"}.getStr == "\\prec":
    for side in [row{"left"}, row{"right"}]:
      if side{"_type"}.getStr == "RelOp" and side{"op"}.getStr == "\\prec" and
         not side{"in_parens"}.getBool:
        result.add orderElements(side)
      else:
        result.add side
  else:
    result.add row

proc chainNames*(e: JsonNode): seq[string] =
  if isChainRel(e): chainNames(e{"left"}) & chainNames(e{"right"})
  else: @[precElementName(e)]

proc orderText(row: JsonNode): string =
  var parts: seq[string]
  for e in orderElements(row):
    let ns = chainNames(e)
    parts.add(if ns.len > 1: "(" & ns.join(" \\rightarrowtriangle ") & ")" else: ns.join(""))
  parts.join(" \\prec ")

proc bareChain(e: JsonNode): string =
  if isChainRel(e): bareChain(e{"left"}) & " \\rightarrowtriangle " & bareChain(e{"right"})
  elif precElementName(e).len > 0: precElementName(e)
  else: orderText(e)

proc collectChainLinks(n: JsonNode; links: var Table[string, string]) =
  if not isOrderRow(n): return
  for e in orderElements(n):
    let names = chainNames(e)
    for i in 0 ..< names.len - 1:
      if names[i] != "" and names[i + 1] != "": links[names[i]] = names[i + 1]

proc parsePrecedenceEdges(constraints: seq[JsonNode]): seq[(string, string)] =
  for cj in constraints:
    if cj.kind != JObject: continue
    if cj.getOrDefault("_type").getStr != "RelOp": continue
    if cj.getOrDefault("op").getStr != "\\prec": continue
    let left = cj["left"]
    let right = cj["right"]
    let lName = precElementName(left)
    if right.kind == JObject and right.getOrDefault("_type").getStr == "RelOp" and
       right.getOrDefault("op").getStr == "\\prec":
      let rlName = precElementName(right["left"])
      if lName != "" and rlName != "": result.add((lName, rlName))
      result.add parsePrecedenceEdges(@[right])
    else:
      let rName = precElementName(right)
      if lName != "" and rName != "": result.add((lName, rName))

proc precedenceCycle(edges: seq[(string, string)]; left: seq[string]): seq[string] =
  var prevOf = initTable[string, string]()
  for (a, b) in edges:
    if a in left and b in left and b notin prevOf: prevOf[b] = a
  var back: seq[string]
  var cur = left[0]
  while cur notin back:
    back.add cur
    cur = prevOf[cur]
  let cyc = back[back.find(cur) .. ^1]
  result = @[cyc[0]]
  for k in countdown(cyc.len - 1, 1): result.add cyc[k]
  result.add cyc[0]

proc topSortPrecedence(edges: seq[(string, string)]): tuple[order, cycle: seq[string]] =
  var allNames: seq[string]
  var inDegree = initTable[string, int]()
  var adj = initTable[string, seq[string]]()
  for (a, b) in edges:
    if a notin allNames: allNames.add a
    if b notin allNames: allNames.add b
    if a notin inDegree: inDegree[a] = 0
    if b notin inDegree: inDegree[b] = 0
    adj.mgetOrPut(a, @[]).add b
    inDegree[b] = inDegree[b] + 1
  var queue: seq[string]
  for name in allNames:
    if inDegree.getOrDefault(name, 0) == 0: queue.add name
  while queue.len > 0:
    let node = queue[0]
    queue.delete(0)
    result.order.add node
    if adj.hasKey(node):
      for next in adj[node]:
        inDegree[next] = inDegree[next] - 1
        if inDegree[next] == 0: queue.add next
  for name in allNames:
    if name notin result.order: result.cycle.add name

proc precCycleText(descName: string; edges: seq[(string, string)]; cycle: seq[string]): string =
  let path = precedenceCycle(edges, cycle)
  if path.len == 2:
    return descName & ": its \\prec lines put " & path[0] & " before itself (" &
           path.join(" \\prec ") & "), so it can never be tried. \\prec gives the order the " &
           "rules are tried in."
  descName & ": its \\prec lines go round in a circle, " &
    path.join(" \\prec ") & ", so none of " & path[0 ..< ^1].join(", ") &
    " can be tried first. \\prec gives the order the rules are tried in, and an " &
    "order needs a first."

proc precedenceErrors*(describes: seq[JsonNode]): seq[string] =
  var names: seq[string]
  var rows = initTable[string, seq[JsonNode]]()
  for d in describes:
    let nm = d{"name"}.getStr
    let tr = d{"trait"}
    if nm.len == 0 or tr.isNil or tr.kind != JObject or tr{"_type"}.getStr != "Constraints": continue
    if nm notin names: names.add nm
    for sn in tr{"statements"}.getElems:
      if sn.kind != JNull: rows.mgetOrPut(nm, @[]).add sn
  for nm in names:
    let edges = parsePrecedenceEdges(rows.getOrDefault(nm))
    let (_, cycle) = topSortPrecedence(edges)
    if cycle.len > 0: result.add precCycleText(nm, edges, cycle)

proc ruleOpsIn*(j: JsonNode; acc: var seq[string]) =
  if j.isNil: return
  case j.kind
  of JObject:
    let t = j{"_type"}.getStr
    if t in ["RelOp", "DirectedEdge"] and j{"op"}.getStr in ["\\Rsh", "\\Mapsto", "\\rightarrowtriangle"]:
      if j{"op"}.getStr notin acc: acc.add j{"op"}.getStr
    if t == "RevScanDir" and "^{\\blacktriangleleft}" notin acc: acc.add "^{\\blacktriangleleft}"
    for k, v in j: ruleOpsIn(v, acc)
  of JArray:
    for v in j: ruleOpsIn(v, acc)
  else: discard

proc unwrapWindowed(node: JsonNode): tuple[core, sub, sup: JsonNode]
proc windowProblem(nm: string; row: JsonNode): string

proc evaluatorErrors*(describes: seq[JsonNode]): seq[string] =
  var names: seq[string]
  var rules = initHashSet[string]()
  var evaluator = initHashSet[string]()
  var outside = initTable[string, seq[string]]()
  for d in describes:
    let nm = d{"name"}.getStr
    if nm.len == 0: continue
    if nm notin names: names.add nm
    let isEval = d{"evaluator"}.getBool
    if isEval: evaluator.incl nm
    var ops: seq[string]
    ruleOpsIn(d{"trait"}, ops)
    if isEval:
      if "\\Rsh" in ops or "\\Mapsto" in ops: rules.incl nm
    elif ops.len > 0:
      let cur = addr outside.mgetOrPut(nm, @[])
      for o in ops:
        if o notin cur[]: cur[].add o
  for d in describes:
    let nm = d{"name"}.getStr
    if nm.len == 0 or not d{"evaluator"}.getBool: continue
    let tr = d{"trait"}
    if tr.isNil or tr.kind != JObject or tr{"_type"}.getStr != "Constraints": continue
    var hasOrder = false
    var tops, subs: seq[string]
    var said = false
    for row in tr{"statements"}.getElems:
      if row.kind != JObject: continue
      if isChainRel(row) and not row{"in_parens"}.getBool and not said:
        said = true
        result.add "the evaluator " & nm & " writes a chain of actions, " &
          bareChain(row) & ", outside its order of operations: a " &
          "chain is written in parentheses in the order, as (A \\rightarrowtriangle B) \\prec C, " &
          "and anywhere else it means nothing."
      if row{"order_row"}.getBool and not isOrderRow(row):
        continue
      if not isOrderRow(row): continue
      if not row{"order_row"}.getBool:
        result.add "the evaluator " & nm & " has an order of operations below its \\hline (" &
          orderText(row) &
          "): its order is the one row above the \\hline, and its rules are below it."
        continue
      hasOrder = true
      for e in orderElements(row):
        if isChainRel(e) and not e{"in_parens"}.getBool and not said:
          said = true
          result.add "the evaluator " & nm & " writes a chain of actions, " &
            bareChain(e) & ", without parentheses: a chain is " &
            "written in parentheses in the order, as (A \\rightarrowtriangle B) \\prec C."
        let ns = chainNames(e)
        if ns.len > 0 and ns[0] notin tops: tops.add ns[0]
        for k in 1 ..< ns.len:
          if ns[k] notin subs: subs.add ns[k]
    for row in tr{"statements"}.getElems:
      if row.kind != JObject: continue
      proc nestedRule(j: JsonNode; top: bool): string =
        if j.isNil: return ""
        case j.kind
        of JObject:
          if not top and j{"_type"}.getStr == "RelOp" and j{"op"}.getStr in ["\\Rsh", "\\Mapsto"]:
            return j{"op"}.getStr
          for k, v in j:
            let r = nestedRule(v, false)
            if r.len > 0: return r
        of JArray:
          for v in j:
            let r = nestedRule(v, false)
            if r.len > 0: return r
        else: discard
        ""
      let topRule = row{"_type"}.getStr == "RelOp" and row{"op"}.getStr in ["\\Rsh", "\\Mapsto"]
      let inner = if topRule: nestedRule(row{"right"}, false) else: nestedRule(row, true)
      if inner.len > 0:
        result.add "the evaluator " & nm & " has a row with " & inner & " inside something " &
          "else: a rule is a row of its own, ACTION " & inner & " ..., its right side " &
          "everything after the " & inner & ", not a part of a longer row."
    if not hasOrder:
      result.add "the evaluator " & nm & " has no order of operations of two actions or more: " &
        "its order, the row above its \\hline, has at least two, A \\prec B or a chain in " &
        "parentheses, (A \\rightarrowtriangle B), and says which is tried first."
    var described, templated, valued: seq[string]
    for row in tr{"statements"}.getElems:
      if row.kind == JObject and row{"_type"}.getStr == "RelOp" and
         row{"op"}.getStr in ["\\Rsh", "\\Mapsto"]:
        let op = row{"op"}.getStr
        let act = extractJsonName(unwrapWindowed(row{"left"}).core)
        described.add act
        if act.len == 0 or (hasOrder and act notin tops and act notin subs):
          result.add "the evaluator " & nm & " has a rule for " & (if act.len == 0: "something that is not an action" else: act) &
            " (" & op & "), which is not in its order of operations: a rule is for an action in the order, " &
            "the row above the \\hline."
        elif act in (if op == "\\Rsh": valued else: templated):
          result.add "the evaluator " & nm & " gives " & act & " two " &
            (if op == "\\Rsh": "values" else: "templates") & " (" & op & "): an action has one."
        if op == "\\Rsh": valued.add act else: templated.add act
        if op == "\\Mapsto" and extractJsonName(unwrapParensJ(row{"right"})).len == 0:
          result.add "the evaluator " & nm & " gives " & act & " no template's name: ACTION \\Mapsto NAME has on its right the name " &
            "of a template defined in a template: section, NAME = \\textrm{..}."
    for act in tops & subs:
      if act.len == 0:
        result.add "the evaluator " & nm & " has something in its order of operations that is not an action: an order is " &
          "of actions' names, as (A \\rightarrowtriangle B) \\prec C."
      elif act in described and act notin templated:
        result.add "the evaluator " & nm & " gives " & act & " a value (\\Rsh) and no template: what it " &
          "matches is its template, " & act & " \\Mapsto TEMPLATE."
      elif act notin described:
        result.add "the evaluator " & nm & " has " & act & " in its order of operations, but " &
          "no rule for it: an action in the order has its template (" & act &
          " \\Mapsto TEMPLATE) and, to replace what it matches, its value (" & act & " \\Rsh VALUE)."
    for row in tr{"statements"}.getElems:
      if row.kind == JObject and row{"_type"}.getStr == "RelOp" and
         row{"op"}.getStr in ["\\Rsh", "\\Mapsto"]:
        let problem = windowProblem(nm, row)
        if problem.len > 0: result.add problem
    for row in tr{"statements"}.getElems:
      if row.kind != JObject or row{"_type"}.getStr != "RelOp" or row{"op"}.getStr != "\\Rsh": continue
      let act = extractJsonName(unwrapWindowed(row{"left"}).core)
      if act in subs and act notin tops:
        result.add "the evaluator " & nm & " gives " & act & " a value (\\Rsh), but " & act &
          " comes after the first action of its chain: the first action's value is what " &
          "replaces the match, and the actions after it only capture tokens that value can use " &
          "(\\#(TOKEN), V \\forall TOKEN)."
    let actions = tops & subs & described
    for row in tr{"statements"}.getElems:
      if row.kind != JObject or row{"_type"}.getStr != "RelOp" or row{"op"}.getStr != "\\Rsh": continue
      var found = ""
      proc positioned(j: JsonNode) =
        if j.isNil or found.len > 0: return
        case j.kind
        of JObject:
          if j{"_type"}.getStr in ["StyledVar", "Symbol"]:
            let b = extractJsonName(j)
            if b.len > 0 and b in actions:
              found = b
              return
          for k, v in j: positioned(v)
        of JArray:
          for v in j: positioned(v)
        else: discard
      positioned(row{"right"})
      if found.len > 0:
        result.add "the evaluator " & nm & " writes the action " & found & " in a value: an action " &
          "is not a value, and nothing in the text is replaced by one; a value uses the tokens " &
          "the actions capture, a token captured more than once counted, \\#(TOKEN), or " &
          "repeated over, V \\forall TOKEN."
  for nm in names:
    if nm in outside:
      result.add "the description of " & nm & " writes " & outside[nm].join(", ") & ", which " &
        "only an evaluator's rules do " &
        "(eval and evalrec take only an evaluator)."
    elif nm in evaluator and nm notin rules:
      result.add "the evaluator " & nm & " has no rewrite rules (ACTION \\Rsh VALUE, ACTION " &
        "\\Mapsto TEMPLATE): an evaluator's table gives them."

proc windowNum(n: JsonNode): bool =
  if n.isNil or n.kind != JObject: return false
  let t = n{"_type"}.getStr
  t == "Number" or (t == "UnaryMinus" and windowNum(n{"expr"}))

proc windowText(n: JsonNode): string =
  if n{"_type"}.getStr == "UnaryMinus": return "-" & windowText(n{"expr"})
  if n.hasKey("written"): return n{"written"}.getStr
  $n{"value"}

proc windowInt(n: JsonNode): (bool, int) =
  if n{"_type"}.getStr == "UnaryMinus":
    let (ok, v) = windowInt(n{"expr"})
    return (ok, -v)
  let v = n{"value"}
  if v.kind == JInt and not n.hasKey("written"): (true, v.getInt)
  elif v.kind == JInt: (n{"written"}.getStr.allCharsInSet(Digits), v.getInt)
  else: (false, 0)

proc unwrapWindowed(node: JsonNode): tuple[core, sub, sup: JsonNode] =
  var cur = node
  var guard = 0
  while cur != nil and cur.kind == JObject and guard < 6:
    inc guard
    let t = cur.getOrDefault("_type").getStr
    if t == "BinOp" and cur.getOrDefault("op").getStr == "^" and result.sup.isNil and
       windowNum(cur.getOrDefault("right")):
      result.sup = cur["right"]
      cur = cur.getOrDefault("left")
      continue
    if t == "Subscript" and result.sub.isNil and windowNum(cur.getOrDefault("subscript")):
      result.sub = cur["subscript"]
      cur = cur.getOrDefault("base")
      continue
    if t == "RevScanDir" and cur.hasKey("expr"):
      cur = cur["expr"]
      continue
    break
  result.core = cur

proc windowProblem(nm: string; row: JsonNode): string =
  let (core, sub, sup) = unwrapWindowed(row{"left"})
  if sub.isNil and sup.isNil: return ""
  let act = extractJsonName(core)
  let written = act & (if sub.isNil: "" else: "_{" & windowText(sub) & "}") &
                (if sup.isNil: "" else: "^{" & windowText(sup) & "}")
  if sup.isNil:
    return "the evaluator " & nm & " writes " & written & ", a window's step but not its " &
      "pass: a window is written " & act & "_{step}^{pass}, each pass taking the matches " &
      "that start in its pass characters and the next pass starting step characters " &
      "after the one before."
  let (supOk, supV) = windowInt(sup)
  if not supOk or supV < 1:
    return "the evaluator " & nm & " writes " & written & ": the pass of a window (its " &
      "superscript, how many characters of the text each pass looks for matches starting " &
      "in) must be an int of at least 1, but it is " & windowText(sup) & "."
  if sub.isNil: return ""
  let (subOk, subV) = windowInt(sub)
  if not subOk or subV < 1 or subV > supV:
    return "the evaluator " & nm & " writes " & written & ": the step of a window (its " &
      "subscript, how many characters after the start of a pass the next pass starts) " &
      "must be an int from 1 to its pass (" & $supV & "), so that no character is left " &
      "out of every pass, but it is " & windowText(sub) & "."
  ""

proc parseActionDefs(constraints: seq[JsonNode]): OrderedTable[string, JsonNode] =
  for cj in constraints:
    if cj.kind != JObject: continue
    if cj.getOrDefault("_type").getStr == "RelOp" and cj.getOrDefault("op").getStr == "\\Rsh":
      let lName = extractJsonName(unwrapWindowed(cj["left"]).core)
      if lName != "": result[lName] = cj["right"]

proc parseWindowSpecs(nm: string; constraints: seq[JsonNode]): Table[string, (int, int)] =
  for cj in constraints:
    if cj.kind != JObject: continue
    if cj.getOrDefault("_type").getStr != "RelOp": continue
    let op = cj.getOrDefault("op").getStr
    if op != "\\Mapsto" and op != "\\Rsh": continue
    let (leftCore, sub, sup) = unwrapWindowed(cj["left"])
    if sup.isNil and sub.isNil: continue
    let problem = windowProblem(nm, cj)
    if problem.len > 0: fail("\\operatorname{eval}: " & problem)
    let lName = extractJsonName(leftCore)
    if lName != "":
      let supV = windowInt(sup)[1]
      result[lName] = ((if sub.isNil: supV else: windowInt(sub)[1]), supV)

proc parseTemplateLinks(constraints: seq[JsonNode]): Table[string, string] =
  for cj in constraints:
    if cj.kind != JObject: continue
    if cj.getOrDefault("_type").getStr == "RelOp" and cj.getOrDefault("op").getStr == "\\Mapsto":
      let (leftCore, _, _) = unwrapWindowed(cj["left"])
      let lName = extractJsonName(leftCore)
      let rName = extractJsonName(cj["right"])
      if lName != "" and rName != "": result[lName] = rName

proc firstMatch(c: TCtx; input: string; tmpl: seq[Value]; reverse: bool): tuple[start: int, m: Match] =
  if reverse: return endingLast(c, input, tmpl, input.len)
  for start in charIndex(input).starts:
    let m = matchLang(c, input, start, tmpl)
    if m.matched and m.newCursor > start: return (start, m)
  (-1, (false, 0, initTable[string, Value](), @[]))

proc rewriteEval*(c: TCtx; hooks: EvalHooks; describeName, input: string): Value =
  let descName = describeName
  let was = wholeOnly
  wholeOnly = false
  defer: wholeOnly = was
  let dt = c.te.lookupTraits(descName)
  if dt.isNone: return newStr(input)
  var constraintJsons: seq[JsonNode]
  var paramNames: seq[string]
  for item in dt.get:
    if item.kind == trRow: constraintJsons.add item.j
    elif item.kind == trParams:
      for p in item.params: paramNames.add p
  let precEdges = parsePrecedenceEdges(constraintJsons)
  let (precOrder0, cycle) = topSortPrecedence(precEdges)
  if cycle.len > 0:
    fail("\\operatorname{eval}: " & precCycleText(descName, precEdges, cycle))
  var precOrder = precOrder0
  var reverseActions: seq[string]
  for cj in constraintJsons: collectReverseActions(cj, reverseActions)
  let actionDefs = parseActionDefs(constraintJsons)
  let templateLinks = parseTemplateLinks(constraintJsons)
  let windowSpecs = parseWindowSpecs(descName, constraintJsons)
  var chainLinks = initTable[string, string]()
  for cj in constraintJsons: collectChainLinks(cj, chainLinks)
  if precOrder.len == 0:
    for cj in constraintJsons:
      if isOrderRow(cj):
        for e in orderElements(cj):
          let ns = chainNames(e)
          if ns.len > 0 and ns[0] != "" and ns[0] notin precOrder: precOrder.add ns[0]
  if precOrder.len == 0:
    fail("\\operatorname{eval}: " & descName & " has no order of operations: an evaluator has at least " &
         "two actions, in order (A \\prec B) or in a chain ((A \\rightarrowtriangle B)).")
  var current = input
  proc loopError(what: string) {.noreturn.} =
    fail("\\operatorname{eval}: " & descName & ": " & what & " brings the text back to a state it " &
         "was already in, so it would never finish.")
  proc getTemplate(name: string): seq[Value] =
    let v = c.lookupVar(name)
    if v != nil and v.kind == vkList: v.items else: @[]
  proc evalPrepared(orig, prepared: JsonNode; caps: seq[(string, Value)]): Value =
    if cast[pointer](prepared) == cast[pointer](orig): hooks.evalAction(orig, caps) else: hooks.evalOnce(prepared, caps)
  proc countTokens(n: JsonNode; counts: Table[string, int]; caps: seq[(string, Value)]): JsonNode =
    if n.isNil: return n
    case n.kind
    of JObject:
      if jt(n) == "Cardinality":
        let t = extractJsonName(n.getOrDefault("expr"))
        if t.len > 0 and isTokenName(c.te, t):
          return %*{"_type": "Number", "value": counts.getOrDefault(t, 0)}
      if jt(n) == "LogicOp" and jop(n) == "\\forall":
        let t = extractJsonName(n.getOrDefault("right"))
        if t.len == 0 or not isTokenName(c.te, t):
          fail("\\operatorname{eval}: " & descName & ": V \\forall T in a value repeats V once for each capture of " &
               "the token T in this match, but " &
               (if t.len > 0: t else: "what is written after \\forall") & " is not a token.")
        var joined = ""
        let k = counts.getOrDefault(t, 0)
        if k > 0:
          let left = n.getOrDefault("left")
          let once = spliceText(evalPrepared(left, countTokens(left, counts, caps), caps))
          for _ in 1 .. k: joined.add once
        return %*{"_type": "StringLiteral", "value": joined, "text": true}
      var changed = false
      var parts: seq[(string, JsonNode)]
      for k, v in n:
        let w = countTokens(v, counts, caps)
        if cast[pointer](w) != cast[pointer](v): changed = true
        parts.add((k, w))
      if not changed: return n
      result = newJObject()
      for (k, w) in parts: result[k] = w
    of JArray:
      var changed = false
      var parts: seq[JsonNode]
      for v in n:
        let w = countTokens(v, counts, caps)
        if cast[pointer](w) != cast[pointer](v): changed = true
        parts.add w
      if not changed: return n
      result = newJArray()
      for w in parts: result.add w
    else: result = n
  proc uncaptured(act, tmplName: string; value: JsonNode; caps: seq[(string, Value)]) =
    var used: seq[string]
    collectJsonNames(value, used)
    for u in used:
      if u == act or u in templateLinks or u in actionDefs: continue
      if not isTokenName(c.te, u): continue
      var have = false
      for (n, _) in caps:
        if n == u: have = true
      if not have:
        fail("\\operatorname{eval}: " & descName & ": the value of " & act & " uses " & u & ", which its template " &
             (if tmplName.len > 0: tmplName & " " else: "") & "does not hold" &
             (if chainLinks.hasKey(act): ", nor did an action after it in its chain capture it in " &
                "this match" else: "") &
             ", so it has nothing for it: what is inside a capture is reached through a chain " &
             "of actions, (A \\rightarrowtriangle B), in the order of operations.")
  var seenSteps = initHashSet[string]()
  seenSteps.incl current
  while true:
    var replaced = false
    var lastAction = ""
    for actionName in precOrder:
      let normalizedAction = actionName
      if not actionDefs.hasKey(normalizedAction): continue
      let actionAst = actionDefs[normalizedAction]
      let revScan = normalizedAction in reverseActions
      var outerTemplateName = ""
      var outerTmpl: seq[Value]
      if templateLinks.hasKey(normalizedAction):
        outerTemplateName = templateLinks[normalizedAction]
        outerTmpl = getTemplate(outerTemplateName)
      if chainLinks.hasKey(normalizedAction) and outerTmpl.len > 0:
        let headAction = normalizedAction
        var subCaps = initTable[string, seq[string]]()
        var subCapsAct = initTable[string, string]()
        proc gotOf(caps: Table[string, Value]): seq[(string, string)] =
          for k, v in caps:
            if '\x00' notin k: result.add((k, textOf(v)))
        proc chainScan(act, region: string; depth: int): tuple[count: int, deepest: seq[string]] =
          if depth > chainLinks.len + 1:
            fail("\\operatorname{eval}: " & descName & ": the \\rightarrowtriangle chain through " & act &
                 " loops back on itself.")
          if region.len == 0: return
          var tmpl: seq[Value]
          if templateLinks.hasKey(act): tmpl = getTemplate(templateLinks[act])
          if tmpl.len == 0: return
          let hasNext = chainLinks.hasKey(act)
          let nextAct = if hasNext: chainLinks[act] else: ""
          let revHere = act in reverseActions
          let (winSub, winSup) = windowSpecs.getOrDefault(act, (0, 0))
          var caught, deep: seq[string]
          proc emit(sub: string; got: seq[(string, string)]) =
            caught.add sub
            for (tk, tv) in got:
              subCaps.mgetOrPut(tk, @[]).add tv
              subCapsAct[tk] = act
            if hasNext and sub.len > 0:
              let r = chainScan(nextAct, sub, depth + 1)
              for d in r.deepest: deep.add d
          var hits = initTable[(int, int), (string, seq[(string, string)])]()
          proc revAt(rightLimit: int): (int, int) =
            let (start, m) = endingLast(c, region, tmpl, rightLimit)
            if start < 0: return (-1, -1)
            result = (withBoundaries(c, region, start, m)[0], m.newCursor)
            hits[result] = (region[start ..< m.newCursor], gotOf(m.captures))
          proc fwdAt(cur: int): (int, int) =
            let m = matchLang(c, region, cur, tmpl)
            if not m.matched or m.newCursor == cur: return (cur, cur)
            result = (cur, withBoundaries(c, region, cur, m)[1])
            hits[result] = (region[cur ..< m.newCursor], gotOf(m.captures))
          let at = if revHere: revAt else: fwdAt
          for f in windowedFinds(region, winSub, winSup, revHere, at):
            let (sub, got) = hits[f]
            emit(sub, got)
          if not hasNext or deep.len == 0: deep = caught
          (caught.len, deep)
        block chainStep:
          let (mStart, head) = firstMatch(c, current, outerTmpl, revScan)
          if mStart < 0: break chainStep
          let headSpan = current[mStart ..< head.newCursor]
          let (spanStart, spanEnd) = withBoundaries(c, current, mStart, head)
          subCaps.clear()
          subCapsAct.clear()
          let r = chainScan(chainLinks[headAction], headSpan, 1)
          var caps: seq[(string, Value)]
          var counts = initTable[string, int]()
          for capName, capVal in head.captures:
            if '\x00' in capName: continue
            caps.add((capName, if capName.startsWith(lenPrefix): capVal else: captureToValue(textOf(capVal))))
            counts[capName] = 1
          var several: seq[(string, string, int)]
          for tk, vs in subCaps:
            if counts.hasKey(tk): continue
            counts[tk] = vs.len
            if vs.len == 1:
              caps.add((tk, captureToValue(vs[0])))
              caps.add((lenKey(tk), newStr(vs[0])))
            else: several.add((tk, subCapsAct[tk], vs.len))
          let valueAst = countTokens(actionAst, counts, caps)
          var used: seq[string]
          collectJsonNames(valueAst, used)
          for u in used:
            for (tk, sa, n) in several:
              if tk != u: continue
              fail("\\operatorname{eval}: " & descName & ": the value of " & headAction & " uses " & tk & ", which " & sa &
                   ", after " & headAction & " in its chain, captured " & $n & " times in this match: " &
                   "a token captured more than once is counted, \\#(" & tk & "), or repeated over, " &
                   "V \\forall " & tk & ", and is not itself one capture.")
          uncaptured(headAction, templateLinks.getOrDefault(headAction), valueAst, caps)
          let replacement = spliceText(evalPrepared(actionAst, valueAst, caps))
          if hooks.rec != nil:
            for d in r.deepest:
              hooks.rec.caps.add newList(@[captureToValue(d)])
              hooks.rec.after.add newStr(replacement)
              hooks.rec.acts.add newToken(headAction)
          current = current[0 ..< spanStart] & replacement & current[spanEnd .. ^1]
          replaced = true
        if replaced:
          lastAction = headAction
          break
        continue
      if outerTmpl.len == 0: continue
      block oneStep:
        let (start, m) = firstMatch(c, current, outerTmpl, revScan)
        if start < 0: break oneStep
        let span = withBoundaries(c, current, start, m)
        let captures = m.captures
        var caps: seq[(string, Value)]
        var counts = initTable[string, int]()
        for capName, capVal in captures:
          if '\x00' in capName: continue
          caps.add((capName, if capName.startsWith(lenPrefix): capVal else: captureToValue(textOf(capVal))))
          counts[capName] = 1
        let valueAst = countTokens(actionAst, counts, caps)
        uncaptured(normalizedAction, outerTemplateName, valueAst, caps)
        let actionResult = evalPrepared(actionAst, valueAst, caps)
        let resultStr = spliceText(actionResult)
        if hooks.rec != nil:
          var ordCaps: seq[Value]
          for i, item in outerTmpl:
            if item.kind == vkToken:
              let v = capAt(captures, item.tok, i)
              if v != nil: ordCaps.add captureToValue(textOf(v))
          hooks.rec.caps.add newList(ordCaps)
          hooks.rec.after.add actionResult
          hooks.rec.acts.add newToken(normalizedAction)
        current = current[0 ..< span[0]] & resultStr & current[span[1] .. ^1]
        replaced = true
      if replaced:
        lastAction = normalizedAction
        break
    if not replaced: break
    if current in seenSteps: loopError("action " & lastAction)
    seenSteps.incl current
  captureToValue(current)
