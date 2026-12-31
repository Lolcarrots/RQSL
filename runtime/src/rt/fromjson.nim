import std/[json, strutils, sets, tables]
import ir, stmtgraph, builtins, bullet
from values import anyText

var programFunctions = initHashSet[string]()
var programValues = initHashSet[string]()

proc isFunctionName*(name: string): bool =
  if name in programFunctions: return true
  if name in programValues: return false
  name in builtinNames or name.startsWith("\\operatorname{") or
    name.endsWith("'")

proc elemsOf(j: JsonNode): seq[JsonNode] =
  if j.isNil or j.kind != JArray: @[] else: j.elems

proc bareOf(j: JsonNode): JsonNode =
  result = j
  while result != nil and result.kind == JObject and result{"_type"}.getStr == "Parens": result = result{"expr"}

proc allStatements(j: JsonNode): bool =
  let u = bareOf(j)
  if u.isNil or u.kind != JObject: return false
  case u{"_type"}.getStr
  of "SquareBracket", "Boolean": true
  of "Not": allStatements(u{"expr"})
  of "LogicOp": u{"op"}.getStr != "\\merge" and allStatements(u{"left"}) and allStatements(u{"right"})
  else: false

proc oneTruth(j: JsonNode): JsonNode =
  if bareOf(j){"_type"}.getStr == "LogicOp" and allStatements(j): %*{"_type": "SquareBracket", "content": j}
  else: j

proc notInRows(j: JsonNode) =
  if j.kind == JObject:
    if j{"_type"}.getStr == "RelOp" and j{"op"}.getStr in ["\\in", "\\notin"]:
      var r = j{"right"}
      while r != nil and r{"_type"}.getStr == "Parens": r = r{"expr"}
      while r != nil and r{"_type"}.getStr == "Not":
        j["op"] = %(if j["op"].getStr == "\\in": "\\notin" else: "\\in")
        j["right"] = r["expr"]
        r = j["right"]
        while r != nil and r{"_type"}.getStr == "Parens": r = r{"expr"}
      if j.hasKey("right"): j["right"] = oneTruth(j["right"])
    for _, v in j: notInRows(v)
  elif j.kind == JArray:
    for v in j: notInRows(v)

proc aboutTokens*(j: JsonNode): bool =
  if j.isNil or j.kind != JObject: return false
  case j{"_type"}.getStr
  of "Finv", "Bullet": true
  of "Parens", "Not": aboutTokens(j{"expr"})
  of "LogicOp": aboutTokens(j{"left"}) or aboutTokens(j{"right"})
  of "RelOp":
    proc isCount(x: JsonNode): bool =
      if x.isNil or x.kind != JObject: return false
      case x{"_type"}.getStr
      of "Parens": isCount(x{"expr"})
      of "Cardinality": true
      of "StringLiteral": not x{"text"}.getBool and x{"value"}.getStr == "CharCount"
      of "RelOp": isCount(x{"left"}) or isCount(x{"right"})
      else: false
    isCount(j)
  else: false

proc onlyDescribes*(j: JsonNode): bool = aboutTokens(j) or namesSome(j)

proc kindOfText(j: JsonNode): bool =
  if j.isNil or j.kind != JObject: return false
  case j{"_type"}.getStr
  of "Parens", "Not": kindOfText(j{"expr"})
  of "LogicOp": j{"left"}{"_type"}.getStr == "StringLiteral" or j{"right"}{"_type"}.getStr == "StringLiteral" or
                kindOfText(j{"left"}) or kindOfText(j{"right"})
  of "StringLiteral": not j{"text"}.getBool and j{"value"}.getStr in textClasses
  else: false

proc markStatement(n: Node) =
  if n.isNil: return
  case n.kind
  of nRel: n.inBrackets = true
  of nLogic, nNot, nParens:
    for k in n.kids: markStatement(k)
  else: discard

proc statementShaped(n: Node): bool =
  if n.isNil: return false
  case n.kind
  of nRel, nLogic, nNot, nBigLogic, nSym, nStyled, nCall, nIndex, nAccess, nCases, nUnsupported, nTypedAs:
    true
  of nParens:
    n.kids.len == 1 and statementShaped(n.kids[0])
  else:
    false

proc conv*(j: JsonNode): Node
proc convKeepingParens(j: JsonNode): Node

proc readMethod(n: Node; j: JsonNode) =
  let m = j{"method"}
  if m != nil and m.kind == JString:
    n.intMethod = m.getStr
    let o = j{"options"}
    if o != nil and o.kind != JNull: n.intOpts = conv(o)
const notAnEdge = " is not an edge: the edges of a graph are \\to, \\rightarrow, \\xrightarrow{w} and " &
    "\\leftrightarrow, each written between two nodes, and \\nrightarrow says there is no edge from one to the " &
    "other."

proc edgeOf(j: JsonNode): Node
proc convWhen(j: JsonNode): Node

proc convOpt(j: JsonNode): Node =
  if j.isNil or j.kind == JNull: nil else: conv(j)

proc withKids*(n: Node; kids: varargs[Node]): Node =
  for k in kids: n.kids.add k
  n

const accessTypes = ["IndexAccess", "Subscript", "MultiAccess", "NodeAccess", "EdgeAccess",
                     "WeightAccess", "SpawnAccess"]

proc isFamName*(nm, fam: string): bool =
  if not nm.startsWith(fam): return false
  for c in nm[fam.len .. ^1]:
    if c notin {'0'..'9'}: return false
  true

proc accessBase(j: JsonNode): JsonNode =
  case j{"_type"}.getStr
  of "IndexAccess", "Subscript", "MultiAccess", "NodeAccess", "EdgeAccess", "WeightAccess",
     "SpawnAccess":
    j{"base"}
  else: nil

proc parseLit(s: string; v: var int64): bool =
  try:
    v = parseBiggestInt(s)
    true
  except ValueError:
    false

proc bindName(j: JsonNode): string =
  if j.isNil or j.kind != JObject: return ""
  if j{"_type"}.getStr == "StyledVar":
    return "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
  j{"name"}.getStr

proc rangeTuple(key: JsonNode): Node =
  result = leaf(nTuple)
  if key{"_type"}.getStr == "PositionRuns":
    for r in elemsOf(key{"runs"}):
      result.kids.add leaf(nTuple).withKids(conv(r{"first"}), conv(r{"last"}))
  else:
    result.kids.add leaf(nTuple).withKids(conv(key{"first"}), conv(key{"last"}))

proc keySteps(key: JsonNode; fam: string; cons: JsonNode; steps: var seq[Step];
              bare = false): string =
  let first = steps.len
  defer:
    if bare and key{"_type"}.getStr != "Tuple":
      for k in first ..< steps.len: steps[k].bare = true
  if key.isNil or key.kind != JObject: return "an access without a position"
  let c = convOpt(cons)
  case key{"_type"}.getStr
  of "Number":
    let v = key["value"]
    if v.kind == JInt:
      steps.add Step(fam: fam, lit: v.getBiggestInt, cons: c)
      return ""
    steps.add Step(fam: fam, pos: conv(key), cons: c)
  of "UnaryMinus":
    let e = key{"expr"}
    if e.kind == JObject and e{"_type"}.getStr == "Number" and e["value"].kind == JInt:
      steps.add Step(fam: fam, lit: -e["value"].getBiggestInt, cons: c)
    else:
      steps.add Step(fam: fam, pos: conv(key), cons: c)
  of "Symbol", "StyledVar":
    let nm = key{"name"}.getStr
    var v: int64
    if parseLit(nm, v): steps.add Step(fam: fam, lit: v, cons: c)
    elif isFamName(nm, fam): steps.add Step(fam: fam, name: nm, cons: c)
    else: steps.add Step(fam: fam, pos: conv(key), cons: c)
  of "PositionRange", "PositionRuns":
    if cons != nil and cons.kind != JNull: return "a constraint on a run of positions"
    steps.add Step(fam: fam, pos: rangeTuple(key), range: true,
                   runs: key{"_type"}.getStr == "PositionRuns")
  of "Tuple":
    if cons != nil and cons.kind != JNull: return "a constraint on a subscript of several positions"
    for e in elemsOf(key{"elements"}):
      let wrapped = e.kind == JObject and e{"_type"}.getStr in ["StyledVar", "RelOp", "LogicOp"]
      let own = familyOf(e{"style"}.getStr)
      let r = keySteps(e, (if own.len > 0: own else: fam), nil, steps, not wrapped)
      if r.len > 0: return r
  else:
    steps.add Step(fam: fam, pos: conv(key), cons: c)
  ""

proc stepsOf(j: JsonNode; steps: var seq[Step]): string =
  case j{"_type"}.getStr
  of "IndexAccess": keySteps(j{"index"}, "idx", j{"constraint"}, steps)
  of "Subscript": keySteps(j{"subscript"}, "idx", nil, steps, bare = true)
  of "NodeAccess": keySteps(j{"node"}, "node", j{"constraint"}, steps)
  of "EdgeAccess": keySteps(j{"edge"}, "edge", j{"constraint"}, steps)
  of "WeightAccess": keySteps(j{"weight"}, "weight", j{"constraint"}, steps)
  of "SpawnAccess": keySteps(j{"spawn"}, "spawn", j{"constraint"}, steps)
  of "MultiAccess":
    for a in elemsOf(j{"accessors"}):
      let fam = a{"type"}.getStr
      if fam notin ["idx", "node", "edge", "weight", "spawn"]: return "the accessor family " & fam
      let nm = a{"name"}.getStr
      let c = convOpt(a{"constraint"})
      var v: int64
      if a.hasKey("pos") and a["pos"]{"_type"}.getStr in ["PositionRange", "PositionRuns"]:
        if c != nil: return "a constraint on a run of positions"
        steps.add Step(fam: fam, pos: rangeTuple(a["pos"]), range: true,
                       runs: a["pos"]{"_type"}.getStr == "PositionRuns")
      elif a.hasKey("pos"):
        steps.add Step(fam: fam, pos: conv(a["pos"]), cons: c)
      elif parseLit(nm, v): steps.add Step(fam: fam, lit: v, cons: c)
      elif isFamName(nm, fam): steps.add Step(fam: fam, name: nm, cons: c)
      elif nm.len == 0: return "a position that could not be read"
      else: steps.add Step(fam: fam, pos: Node(kind: nSym, sym: nm), cons: c)
    ""
  else: "the access " & j{"_type"}.getStr

proc convAccess(j: JsonNode): Node =
  var chain: seq[JsonNode]
  var cur = j
  proc identityRoot(x: JsonNode): bool =
    let b = x{"base"}
    x{"_type"}.getStr == "Subscript" and b != nil and b.kind == JObject and
      b{"_type"}.getStr == "StyledVar" and b{"style"}.getStr == "mathbb" and b{"name"}.getStr == "I"
  while cur.kind == JObject and cur{"_type"}.getStr in accessTypes and not identityRoot(cur):
    chain.add cur
    cur = accessBase(cur)
  if cur.isNil or cur.kind != JObject: return unsupported("an access without a base")
  let rootT = cur{"_type"}.getStr
  if chain.len == 1 and rootT == "Set" and chain[0]{"_type"}.getStr == "IndexAccess":
    let key = chain[0]{"index"}
    if key.kind == JObject and key{"_type"}.getStr in ["Symbol", "StyledVar"] and
       isFamName(key{"name"}.getStr, "idx"):
      result = Node(kind: nAccess, steps: @[Step(fam: "idx", name: key{"name"}.getStr,
                    cons: convOpt(chain[0]{"constraint"}), positions: true)])
      result.kids.add conv(cur)
      return
  var steps: seq[Step]
  for k in countdown(chain.high, 0):
    let r = stepsOf(chain[k], steps)
    if r.len > 0: return unsupported(r)
  var ranged = false
  for st in steps:
    if st.range: ranged = true
  if ranged:
    result = Node(kind: nAccess, steps: steps)
    result.kids.add conv(cur)
    return
  var special = rootT in ["Set", "BoldParens", "GraphSet"] or steps.len != chain.len
  for st in steps:
    if st.name.len > 0 or st.cons != nil or st.fam != "idx": special = true
  for c in chain:
    if c{"_type"}.getStr == "MultiAccess": special = true
  if not special:
    result = conv(cur)
    for k in countdown(chain.high, 0):
      let key = if chain[k]{"_type"}.getStr == "Subscript": chain[k]{"subscript"} else: chain[k]{"index"}
      result = leaf(nIndex).withKids(result, conv(key))
      result.bareSub = chain[k]{"_type"}.getStr == "Subscript"
    return
  result = Node(kind: nAccess, steps: steps)
  result.kids.add conv(cur)

proc refText(j: JsonNode): string =
  if j.isNil or j.kind != JObject: return ""
  proc all(xs: JsonNode): seq[string] =
    for x in elemsOf(xs):
      let t = refText(x)
      if t.len == 0: return @[]
      result.add t
  case j{"_type"}.getStr
  of "Number":
    let v = j{"value"}
    if v.kind == JInt: $v.getBiggestInt
    else:
      let f = v.getFloat
      if f == f and abs(f) < 9.2e18 and f == float64(int64(f)): $int64(f) else: $f
  of "Symbol": j{"name"}.getStr
  of "StyledVar": "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
  of "BinOp", "RelOp":
    let (l, r) = (refText(j{"left"}), refText(j{"right"}))
    if l.len == 0 or r.len == 0: "" else: "(" & l & " " & j{"op"}.getStr & " " & r & ")"
  of "FuncCall":
    let a = all(j{"args"})
    if a.len != elemsOf(j{"args"}).len: "" else: j{"name"}.getStr & "(" & a.join(", ") & ")"
  of "Fraction":
    let (a, b) = (refText(j{"numerator"}), refText(j{"denominator"}))
    if a.len == 0 or b.len == 0: "" else: "(" & a & "/" & b & ")"
  of "UnaryMinus":
    let e = refText(j{"expr"})
    if e.len == 0: "" else: "-" & e
  of "StringLiteral": "\"" & j{"value"}.getStr & "\""
  of "Tuple": "<nkTuple>"
  of "Set": "<nkSet>"
  of "Matrix": "<nkMatrix>"
  of "Parens": "<nkParens>"
  else: ""

proc styledName(j: JsonNode): string =
  "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"

proc nameIn(j: JsonNode): string =
  if j.isNil or j.kind != JObject: return ""
  case j{"_type"}.getStr
  of "Symbol": j{"name"}.getStr
  of "StyledVar": styledName(j)
  else: ""

proc iterVarName(j: JsonNode): string =
  case j{"_type"}.getStr
  of "Parens": iterVarName(j{"expr"})
  of "Symbol": j{"name"}.getStr
  of "StyledVar": styledName(j)
  else: ""

const bigLogicOps = ["\\bigvee", "\\bigwedge", "\\bigoplus"]
const bigFoldOps = ["\\bigodot", "\\bigotimes", "\\bigcup", "\\bigcap", "\\biguplus", "\\bigsqcap"]

proc foldOpOf(name: string): BinOp =
  case name
  of "\\bigodot": boOdot
  of "\\bigcup": boCup
  of "\\bigcap": boCap
  of "\\biguplus": boUplus
  of "\\bigsqcap": boSqcap
  else: boOtimes

const bigSubscript* = "a big operator's subscript"

proc bigOperator(kind: NodeKind; j: JsonNode; body: JsonNode): Node =
  let first = j{"lower"}
  let opName = if kind == nSum: "\\sum" elif kind == nProd: "\\prod" else: j{"op"}.getStr
  if j{"index_var"}.kind == JNull or first{"_type"}.getStr in ["RelOp", "Tuple"]:
    result = unsupported(bigSubscript)
    result.refusal = "the subscript of " & opName & " gives its variable a first whole number and the superscript a " &
      "last one, as in " & opName & "_{i=1}^{3}; to go through a list, use its positions, " & opName &
      "_{i=1}^{\\#(LIST)} with LIST_{\\small{i}} in the body"
    return
  let v = iterVarName(j{"index_var"})
  if v.len == 0:
    result = unsupported(bigSubscript)
    result.refusal = "a big operator's variable is a name, as in \\sum_{i=1}^{3}: what is left of the = in its subscript is not one."
    return
  result = case kind
           of nSum: Node(kind: nSum, iterVar: v)
           of nBigLogic:
             let op = j{"op"}.getStr
             Node(kind: nBigLogic, iterVar: v,
                  bigLop: (if op == "\\bigvee": loOr elif op == "\\bigwedge": loAnd else: loXor))
           of nBigFold:
             Node(kind: nBigFold, iterVar: v,
                  foldOp: foldOpOf(j{"op"}.getStr))
           else: Node(kind: nProd, iterVar: v)
  result.kids.add conv(first)
  result.kids.add convOpt(j{"upper"})
  result.kids.add (if body.isNil: nil else: conv(body))

proc convNode(j: JsonNode): Node

proc openBigOp(n: Node): Node =
  var x = n
  while x != nil and not x.inParens:
    case x.kind
    of nSum, nProd, nBigLogic, nBigFold:
      if x.kids[^1].isNil: return x
      x = x.kids[^1]
    of nBin:
      if x.bop != boMul: return nil
      x = x.kids[1]
    of nNeg: x = x.kids[0]
    else: return nil
  nil

proc operatorSub(l: JsonNode): string =
  if l.isNil or l.kind != JObject or l{"_type"}.getStr != "Subscript": return ""
  let b = l{"base"}
  if b.isNil or b.kind != JObject or b{"_type"}.getStr != "FuncCall": return ""
  if elemsOf(b{"args"}).len != 0: return ""
  for k in ["power", "base"]:
    let x = b{k}
    if not x.isNil and x.kind != JNull: return ""
  b{"name"}.getStr

proc limitSub(l: JsonNode): JsonNode =
  if l.isNil or l.kind != JObject: return nil
  let t = l{"_type"}.getStr
  if t notin ["Subscript", "IndexAccess"]: return nil
  let b = l{"base"}
  if b.isNil or b.kind != JObject or b{"_type"}.getStr != "FuncCall" or b{"name"}.getStr != "\\lim":
    return nil
  if elemsOf(b{"args"}).len != 0: return nil
  for k in ["power", "base"]:
    let x = b{k}
    if not x.isNil and x.kind != JNull: return nil
  l{if t == "IndexAccess": "constraint" else: "subscript"}

proc limitNode(sub, body: JsonNode): Node =
  result = Node(kind: nLimit)
  var point: Node = nil
  var sub = sub
  if sub.kind == JObject and sub{"_type"}.getStr == "Tuple":
    let es = elemsOf(sub{"elements"})
    if es.len == 2 and es[1].kind == JObject and es[1]{"_type"}.getStr == "RelOp" and
       es[1]{"op"}.getStr == "\\in" and es[0].kind == JObject:
      let r = es[1]{"right"}
      let v = nameIn(es[1]{"left"})
      if v.len > 0 and v == nameIn(es[0]{"from"}):
        if nameIn(r) notin ["\\mathbb{N}", "\\mathbb{W}", "\\mathbb{Z}"]:
          result = unsupported("a limit over that")
          result.refusal = "a limit over whole numbers is over \\mathbb{N}, \\mathbb{W} or \\mathbb{Z}, as in " &
            "\\lim_{n \\to \\infty, n \\in \\mathbb{W}}, and what comes after \\in in the \\lim of " & v & " is none of them"
          return
        result.limSet = r{"name"}.getStr
        sub = es[0]
  if sub.kind == JObject and sub{"_type"}.getStr == "DirectedEdge" and sub{"op"}.getStr == "\\to" and
     sub{"weight"}.isNil:
    result.limVar = nameIn(sub{"from"})
    point = conv(sub{"to"})
    case sub{"side"}.getStr
    of "+": result.side = 1
    of "-": result.side = -1
    else: discard
  result.kids = @[point, (if body.isNil: nil else: conv(body))]

proc liftJuxt(n: Node): Node =
  if n.isNil: return n
  var k = -1
  case n.kind
  of nBin:
    if n.bop == boPow: k = 0
  of nFact, nTranspose: k = 0
  of nCall:
    if n.fname == "\\operatorname{transpose}" and n.kids.len == 1: k = 0
  else: discard
  if k < 0 or n.kids[k].isNil or not n.kids[k].juxt: return n
  let p = n.kids[k]
  n.kids[k] = p.kids[1]
  result = Node(kind: nBin, bop: p.bop, bopText: p.bopText, juxt: true, beside: true, listBeside: p.listBeside)
  result.kids = @[p.kids[0], n]

var convMemo* = false
var convFrozen* = false
var convTable = initTable[pointer, Node]()

proc conv*(j: JsonNode): Node =
  if convMemo and j != nil and j.kind == JObject:
    let key = cast[pointer](j)
    let known = convTable.getOrDefault(key, nil)
    if known != nil: return known
    if convFrozen:
      return convKeepingParens(j)
    result = convKeepingParens(j)
    convTable[key] = result
    return
  result = convKeepingParens(j)

proc convKeepingParens(j: JsonNode): Node =
  result = convNode(j)
  if result != nil and j.kind == JObject and j{"in_parens"}.getBool:
    if result.bracketed: result = leaf(nParens).withKids(result)
    result.inParens = true
  result = liftJuxt(result)

proc convNode(j: JsonNode): Node =
  if j.isNil or j.kind == JNull: return nil
  if j.kind == JArray:
    result = leaf(nTuple)
    for e in elemsOf(j): result.kids.add conv(e)
    return
  if j.kind != JObject: return unsupported("a JSON " & $j.kind)
  let t = j{"_type"}.getStr
  case t
  of "Number":
    let v = j["value"]
    if v.kind == JInt:
      let i = v.getBiggestInt
      result = Node(kind: nNum, num: float64(i), isInt: true, ival: int64(i), ivalOk: true)
    elif v.kind == JString:
      result = Node(kind: nNum, num: 0.0, isInt: true, bigText: v.getStr)
    else:
      let f = v.getFloat
      let whole = f == f and abs(f) < 9223372036854775808.0 and f == float64(int64(f))
      result = Node(kind: nNum, num: f, isInt: whole, decimal: true, written: j{"written"}.getStr)
  of "Symbol": result = Node(kind: nSym, sym: j["name"].getStr)
  of "StyledVar": result = Node(kind: nStyled, style: j["style"].getStr, sname: j["name"].getStr)
  of "Boolean":
    result = Node(kind: nSym, sym: (if j["value"].getBool: "\\top" else: "\\bot"))
  of "StringLiteral": result = Node(kind: nStr, str: j["value"].getStr, isText: j{"text"}.getBool)
  of "Bullet": result = Node(kind: nStr, str: anyText)
  of "SomeOf": result = conv(j["all"])
  of "BinOp":
    let op = j["op"].getStr
    let (l, r) = (j["left"], j["right"])
    if op in ["*", "\\cdot"]:
      let ls = limitSub(l)
      if ls != nil: return limitNode(ls, r)
      let opName = operatorSub(l)
      if opName.len > 0:
        result = unsupported("the operator " & opName & " with a subscript that binds a name, as in " &
                             opName & "_{x \\in S} BODY")
        result.refusal = opName & " takes no subscript" &
          (if opName in ["\\max", "\\min"]: ": it takes a list, " & opName & "(LIST)"
           else: "") & "."
        return
    if op in ["*", "\\cdot"] and l.kind == JObject and l{"_type"}.getStr in ["Sum", "Product"]:
      return bigOperator((if l{"_type"}.getStr == "Sum": nSum else: nProd), l, r)
    if op in ["*", "\\cdot"] and l.kind == JObject and l{"_type"}.getStr == "BigOp" and
       l{"op"}.getStr in bigLogicOps:
      return bigOperator(nBigLogic, l, r)
    if op in ["*", "\\cdot"] and l.kind == JObject and l{"_type"}.getStr == "BigOp" and
       l{"op"}.getStr in bigFoldOps:
      return bigOperator(nBigFold, l, r)
    var cl: Node = nil
    if op in ["*", "\\cdot"]:
      cl = conv(l)
      let open = openBigOp(cl)
      if open != nil:
        open.kids[^1] = conv(r)
        return cl
    var bop: BinOp
    case op
    of "+": bop = boAdd
    of "-": bop = boSub
    of "*", "\\cdot", "\\times": bop = boMul
    of "/", "\\div": bop = boDiv
    of "^": bop = boPow
    of "\\bmod": bop = boMod
    of "\\odot": bop = boOdot
    of "\\otimes": bop = boOtimes
    of "\\boxdot": bop = boBoxdot
    of "\\bold{times}": bop = boCross
    of "\\cup": bop = boCup
    of "\\cap": bop = boCap
    of "\\uplus": bop = boUplus
    of "\\setminus": bop = boSetminus
    of "\\sqcap": bop = boSqcap
    else: return unsupported("the operator " & op)
    result = Node(kind: nBin, bop: bop, bopText: op, beside: j{"beside"}.getBool).withKids((if cl != nil: cl else: conv(l)), conv(r))
  of "RelOp":
    let op = j["op"].getStr
    if op == "\\in":
      var l = j{"left"}
      while l != nil and l.kind == JObject and l{"_type"}.getStr == "Parens": l = l{"expr"}
      if l != nil and l.kind == JObject and l{"_type"}.getStr == "DirectedEdge" and
         l{"op"}.getStr == "\\mapsto" and l{"from"}{"_type"}.getStr notin ["SquareBracket", "Boolean"]:
        result = unsupported("an edge query (A \\mapsto B) \\in G")
        result.refusal = "\\mapsto" & notAnEdge
        return
      if l != nil and l.kind == JObject and l{"op"}.getStr in ["\\leadsto", "\\looparrowleft"]:
        let t = l{"_type"}.getStr
        if t in ["RelOp", "DirectedEdge"]:
          result = Node(kind: nPath, pathRound: l{"op"}.getStr == "\\looparrowleft")
          result.kids = if t == "RelOp": @[conv(l{"left"}), conv(l{"right"}), conv(j{"right"})]
                        else: @[conv(l{"from"}), conv(l{"to"}), conv(j{"right"})]
          return
    if op == "\\rightarrowtriangle":
      result = leaf(nFallback)
      var cur = j
      while true:
        result.kids.add conv(cur["left"])
        let r = cur["right"]
        if r.kind == JObject and r{"_type"}.getStr == "RelOp" and r{"op"}.getStr == "\\rightarrowtriangle" and
           not r{"in_parens"}.getBool:
          cur = r
        else:
          result.kids.add conv(r)
          break
      return
    if op == "\\triangleright":
      let nm = nameIn(j["left"])
      if nm.len == 0:
        result = unsupported("the relation " & op)
        result.refusal = "\\triangleright has a function's name on its left: F \\triangleright X " &
          "is whether F has been used with X as its argument."
        return
      watchedFuncs.incl nm
      result = Node(kind: nCall, fname: usedWithMark & nm).withKids(conv(j["right"]))
      return
    let only = case op
               of "\\Rsh", "\\Mapsto": "in a rule of an evaluator, ACTION " & op & " VALUE"
               of "\\prec": "in an evaluator's order of operations"
               of "\\leftharpoonup": "in a system's row, TOKEN^{\\prime} \\leftharpoonup RATE"
               of "\\leadsto", "\\looparrowleft": "between two nodes of a graph, (A " & op & " B) \\in GRAPH"
               of "\\colonequals": "after the name of a table, a system or an evaluator, NAME \\colonequals " &
                                   "\\begin{tabular}{|l} .. \\end{tabular}"
               else: ""
    if only.len > 0:
      result = unsupported("the relation " & op)
      result.refusal = op & " is written only " & only & "."
      result.sign = op
      result.sides = @[conv(j["left"]), conv(j["right"])]
      return
    var rop: RelOp
    case op
    of "=", "==": rop = roEq
    of "\\neq", "!=", "<>": rop = roNe
    of "<": rop = roLt
    of ">": rop = roGt
    of "\\leq", "<=", "\\le": rop = roLe
    of "\\geq", ">=", "\\ge": rop = roGe
    of "\\in": rop = roIn
    of "\\notin": rop = roNotIn
    of "\\ni": rop = roNi
    of "\\subset": rop = roSubset
    of "\\subseteq": rop = roSubsetEq
    of "\\supset": rop = roSupset
    of "\\supseteq": rop = roSupsetEq
    of "\\sim": rop = roSim
    else: return unsupported("the relation " & op)
    let right = if op in ["\\in", "\\notin"]: oneTruth(j["right"]) else: j["right"]
    result = Node(kind: nRel, rop: rop, ropText: op, held: j.hasKey("held")).withKids(conv(j["left"]), conv(right))
    if op in ["\\in", "\\notin"] and (j.hasKey("capture") or onlyDescribes(j["right"]) or kindOfText(j["right"])):
      result.descJ = j["right"]
  of "LogicOp":
    let op = j["op"].getStr
    var lop: LogicOp
    case op
    of "\\land", "and", "&&": lop = loAnd
    of "\\lor", "or", "||": lop = loOr
    of "\\oplus", "xor": lop = loXor
    of "\\merge":
      return leaf(nMerge).withKids(conv(j["left"]), conv(j["right"]))
    else: return unsupported("the logic operator " & op)
    result = Node(kind: nLogic, lop: lop).withKids(conv(j["left"]), conv(j["right"]))
  of "Not": result = leaf(nNot).withKids(conv(j["expr"]))
  of "UnaryMinus": result = leaf(nNeg).withKids(conv(j["expr"]))
  of "TypedAs":
    result = Node(kind: nTypedAs)
    for b in elemsOf(j{"bindings"}):
      result.taNames.add bindName(b{"name"})
      result.taTypes.add b{"type"}.getStr
    result.kids = @[conv(j{"expr"})]
    return
  of "FuncCall":
    let fname = j["name"].getStr
    let bj = j{"base"}
    let tj = j{"times"}
    let times = if tj != nil and tj.kind != JNull: conv(tj) else: nil
    if j{"over_lists"}.getBool:
      result = Node(kind: nCall, fname: overListsMark & fname, times: times)
      for a in elemsOf(j{"args"}): result.kids.add conv(a)
      return
    if times != nil:
      result = Node(kind: nCall, fname: fname, times: times)
      for a in elemsOf(j{"args"}): result.kids.add conv(a)
      return
    if fname == "laplacian" and elemsOf(j{"args"}).len == 1 and
       (bj.isNil or bj.kind == JNull):
      result = Node(kind: nNabla, nablaOp: "lap")
      result.kids = @[conv(elemsOf(j{"args"})[0])]
      return
    if not isFunctionName(fname) and (bj.isNil or bj.kind == JNull):
      let m = fname.find('{')
      let nj = if fname.startsWith("\\") and m > 1 and fname.endsWith("}"):
                 %*{"_type": "StyledVar", "style": fname[1 ..< m], "name": fname[m + 1 .. ^2]}
               else: %*{"_type": "Symbol", "name": fname}
      var left = conv(nj)
      let pj = j{"power"}
      if pj != nil and pj.kind != JNull:
        left = Node(kind: nBin, bop: boPow, bopText: "^").withKids(left, conv(pj))
      let args = elemsOf(j{"args"})
      var right: Node
      if args.len == 1:
        right = conv(args[0])
        if right != nil: right.inParens = true
      else:
        right = leaf(nTuple)
        for a in args: right.kids.add conv(a)
      result = Node(kind: nBin, bop: boMul, bopText: "*", juxt: true, beside: true).withKids(left, right)
      if args.len != 1: result.listBeside = fname
      return
    result = Node(kind: nCall, fname: fname,
                  power: convOpt(j{"power"}), base: convOpt(j{"base"}))
    if fname == "\\mathcal{G}" and bj != nil and bj.kind == JObject and
       bj{"_type"}.getStr == "Symbol" and bj{"name"}.getStr.startsWith("\\texttt{") and
       bj{"name"}.getStr.endsWith("}"):
      let t = bj{"name"}.getStr
      result.base = Node(kind: nStr, str: t["\\texttt{".len .. ^2], isText: true)
    if fname == "\\Pr" and
       elemsOf(j{"args"}).len == 1:
      var e = elemsOf(j{"args"})[0]
      let br = leaf(nBrace)
      if e.kind == JObject and e{"_type"}.getStr == "Conditional":
        br.given.add conv(e{"given"})
        e = e{"expr"}
      let c = conv(e)
      br.slots.add c
      br.kids.add c
      result.kids.add br
      return
    if j.hasKey("args"):
      for a in elemsOf(j["args"]): result.kids.add conv(a)
  of "Fraction": result = leaf(nFrac).withKids(conv(j["numerator"]), conv(j["denominator"]))
  of "Sqrt": result = leaf(nSqrt).withKids(conv(j["radicand"]))
  of "NthRoot": result = leaf(nRoot).withKids(conv(j["index"]), conv(j["radicand"]))
  of "IndexAccess", "Subscript", "MultiAccess", "NodeAccess", "EdgeAccess", "WeightAccess",
     "SpawnAccess":
    let b = j{"base"}
    if t == "Subscript" and b != nil and b.kind == JObject and
       b{"_type"}.getStr == "StyledVar" and b{"style"}.getStr == "mathbb" and b{"name"}.getStr == "I":
      return Node(kind: nIdentity).withKids(conv(j{"subscript"}))
    let ls = limitSub(j)
    if ls != nil:
      return limitNode(ls, nil)
    return convAccess(j)
  of "Set":
    let es = elemsOf(j{"elements"})
    result = leaf(nBrace)
    if es.len == 1:
      var e = es[0]
      if e.kind == JObject and e{"_type"}.getStr == "Conditional":
        (block:
          let gv = conv(e{"given"})
          markStatement(gv)
          result.given.add gv)
        e = e{"expr"}
      var u = e
      while u.kind == JObject and u{"_type"}.getStr == "Parens": u = u{"expr"}
      if u.kind == JObject and u{"_type"}.getStr == "Tuple":
        let t = leaf(nTuple)
        for te in elemsOf(u{"elements"}):
          let c = conv(te)
          t.kids.add c
          result.slots.add c
        result.kids.add t
      else:
        let c = conv(e)
        result.slots.add c
        result.kids.add c
    else:
      for e in es:
        if e.kind == JObject and e{"_type"}.getStr == "Conditional":
          (block:
          let gv = conv(e{"given"})
          markStatement(gv)
          result.given.add gv)
          let c = conv(e{"expr"})
          result.slots.add c
          result.kids.add c
        else:
          let c = conv(e)
          result.slots.add c
          result.kids.add c
  of "BoldParens":
    result = leaf(nBold).withKids(conv(j["expr"]))
  of "GraphSet":
    result = leaf(nGraphSet)
    for e in elemsOf(j{"elements"}):
      let op = e{"op"}.getStr
      if op == "\\mapsto" and e{"from"}{"_type"}.getStr in ["SquareBracket", "Boolean"]:
        result.kids.add convWhen(e)
      elif op in ["\\mapsto", "\\leadsto", "\\looparrowleft"]:
        var bad = unsupported("a " & op & " edge")
        bad.refusal = op & notAnEdge
        result.kids.add bad
      else:
        result.kids.add conv(e)
  of "DirectedEdge":
    if j{"op"}.getStr == "\\mapsto": return convWhen(j)
    result = edgeOf(j)
  of "UndirectedEdge":
    result = Node(kind: nEdge, relOp: j{"op"}.getStr("\\leftrightarrow"), directed: false)
    result.kids = @[conv(j["left"]), conv(j["right"]), nil]
  of "NodeIdentity":
    result = leaf(nNodeId).withKids(conv(j["node"]), conv(j["id"]))
  of "Sum": return bigOperator(nSum, j, nil)
  of "BigOp":
    if j{"op"}.getStr in bigLogicOps: return bigOperator(nBigLogic, j, nil)
    if j{"op"}.getStr in bigFoldOps: return bigOperator(nBigFold, j, nil)
    return unsupported("the big operator " & j{"op"}.getStr)
  of "Product": return bigOperator(nProd, j, nil)
  of "Abs": result = leaf(nAbs).withKids(conv(j["expr"]))
  of "Floor": result = Node(kind: nFloor, asInt: j{"returns_int"}.getBool).withKids(conv(j["expr"]))
  of "Ceiling": result = Node(kind: nCeil, asInt: j{"returns_int"}.getBool).withKids(conv(j["expr"]))
  of "RoundNearest": result = Node(kind: nRound, asInt: j{"returns_int"}.getBool).withKids(conv(j["expr"]))
  of "Factorial": result = leaf(nFact).withKids(conv(j["expr"]))
  of "Binomial": result = leaf(nBinom).withKids(conv(j["n"]), conv(j["k"]))
  of "Cases":
    result = leaf(nCases)
    for p in elemsOf(j["pieces"]):
      let c = p{"condition"}
      result.kids.add conv(p["expr"])
      if c.kind != JNull: result.kids.add conv(c)
  of "Tuple":
    result = leaf(nTuple)
    result.inPlaceTemplate = j{"template"}.getBool
    for e in elemsOf(j["elements"]):
      result.kids.add conv(e)
      if result.inPlaceTemplate and e{"_type"}.getStr == "Bullet":
        result = unsupported("\\bullet in a template")
        result.refusal = "a template is made of text and tokens, and \\bullet is not a token: it says a " &
          "token may be any text, X \\in \\bullet, and the template holds the token, $X$."
        return
  of "DefiniteIntegral":
    result = Node(kind: nIntegral, intVar: nameIn(j{"variable"}))
    result.kids = @[conv(j{"lower"}), conv(j{"upper"}), conv(j{"body"})]
    readMethod(result, j)
  of "MultiIntegral":
    var vars: seq[string]
    for d in elemsOf(j{"diffs"}): vars.add nameIn(d)
    let kind = j{"kind"}.getStr
    let want = if kind == "iiint": 3 else: 2
    if vars.len != want:
      result = unsupported("\\" & kind)
      result.refusal = "\\" & kind & " is over " & $want & " variables, each with its \\mathrm{d}, and this one has " &
        $vars.len & "."
      return
    let lo = j{"lower"}
    let up = j{"upper"}
    if up.isNil or up.kind == JNull:
      let tl = if lo != nil and lo.kind == JObject: lo{"left"} else: nil
      if lo != nil and lo.kind == JObject and lo{"_type"}.getStr == "RelOp" and
         lo{"op"}.getStr == "\\in" and tl != nil and tl.kind == JObject and
         tl{"_type"}.getStr == "Tuple":
        var tv: seq[string]
        for e in elemsOf(tl{"elements"}): tv.add nameIn(e)
        result = Node(kind: nIntegral, intVar: (if tv.len > 0: tv[0] else: ""), intForm: ifRegion,
                      intVars: tv, intDiffs: vars)
        result.kids = @[conv(lo{"right"}), conv(j{"body"})]
        readMethod(result, j)
        return
      return unsupported("\\" & kind & " with no region (\\" & kind & "_{a}^{b}, or \\" & kind &
                         "_{(x, y) \\in R})")
    var inner = conv(j{"body"})
    for v in vars:
      let node = Node(kind: nIntegral, intVar: v)
      node.kids = @[conv(lo), conv(up), inner]
      readMethod(node, j)
      inner = node
    inner.intBox = vars.len
    return inner
  of "LineIntegral":
    let up = j{"upper"}
    result = Node(kind: nIntegral, intVar: nameIn(j{"variable"}), intForm: ifLine)
    let d = j{"lower"}
    let l = if d != nil and d.kind == JObject: d{"left"} else: nil
    if (up.isNil or up.kind == JNull) and
       d != nil and d.kind == JObject and d{"_type"}.getStr == "RelOp" and d{"op"}.getStr == "\\in" and
       l != nil and l.kind == JObject and l{"_type"}.getStr == "RelOp" and
       l{"op"}.getStr == "\\looparrowleft":
      result.kids = @[conv(l{"left"}), conv(l{"right"}), conv(d{"right"}), conv(j{"body"})]
    elif up != nil and up.kind != JNull:
      result.kids = @[conv(d), conv(up), conv(j{"body"})]
    else:
      result.kids = @[conv(d), conv(j{"body"})]
  of "SquareBracket":
    let c = j{"content"}
    let notStatement = "square brackets hold one statement, true or false, as in [1 = 2] " &
      "(a list is written in parentheses, (1, 2, 3))"
    if c.isNil or c.kind == JNull or (c.kind == JObject and c{"_type"}.getStr == "Tuple"):
      result = unsupported("square brackets")
      result.refusal = notStatement & "."
      return
    result = conv(c)
    if result != nil:
      if not statementShaped(result):
        result = unsupported("square brackets")
        result.refusal = notStatement & "."
        return
      result.inParens = true
      result.bracketed = true
      markStatement(result)
  of "Parens": result = leaf(nParens).withKids(conv(j["expr"]))
  of "Cardinality": result = leaf(nCard).withKids(conv(j["expr"]))
  of "CharLen": result = leaf(nCharLen).withKids(conv(j["expr"]))
  of "Matrix":
    result = leaf(nMatrix)
    for row in elemsOf(j{"rows"}):
      result.rowLens.add row.len
      for cell in elemsOf(row): result.kids.add conv(cell)
  of "Norm": result = leaf(nNorm).withKids(conv(j["expr"]), convOpt(j{"order"}))
  of "InnerProduct":
    result = leaf(nInner)
    for a in elemsOf(j{"args"}): result.kids.add conv(a)
  of "Gradient", "Divergence", "Curl":
    result = Node(kind: nNabla, nablaOp: (case t
                                          of "Gradient": "grad"
                                          of "Divergence": "div"
                                          else: "curl"))
    for v in elemsOf(j{"vars"}): result.nablaVars.add v.getStr
    result.kids = @[conv(j{"expr"})]
  of "RevScanDir":
    result = unsupported("the construct RevScanDir")
    result.refusal = "^{\\blacktriangleleft} is written only on an action's name, in an evaluator's rule."
  of "Finv":
    result = unsupported("the construct Finv")
    result.refusal = "\\Finv(..) is written only after \\in or \\notin in a description: " &
                     "what fits nothing that is said of a token."
  of "Operatorname":
    let nm = "\\operatorname{" & j{"name"}.getStr & "}"
    result = unsupported(nm & " with no arguments")
    let plain = "\\" & j{"name"}.getStr
    result.refusal =
      if nm in builtinNames: nm & " is a function, and a function is written with its arguments, " & nm & "(..)"
      elif plain in builtinNames: nm & " is written " & plain & ", with its arguments, " & plain & "(..)"
      else: "there is no function by the name of " & nm
  else: return unsupported("the construct " & t)

proc edgeOf(j: JsonNode): Node =
  result = Node(kind: nEdge, relOp: j{"op"}.getStr("\\to"), directed: true)
  result.kids = @[conv(j["from"]), conv(j["to"]), convOpt(j{"weight"})]

proc convWhen(j: JsonNode): Node =
  let f = j["from"]
  let t = j["to"]
  var cond: Node
  var lit = false
  var bad = ""
  if f.kind == JObject and f{"_type"}.getStr == "SquareBracket":
    let c = f{"content"}
    if c.isNil or c.kind == JNull or (c.kind == JObject and c{"_type"}.getStr == "Tuple"):
      bad = "the condition of \\mapsto is one statement, true or false, in square brackets: " &
            "[x > 2] \\mapsto (V)."
    else:
      cond = conv(c)
      markStatement(cond)
  elif f.kind == JObject and f{"_type"}.getStr == "Boolean" and f{"in_parens"}.getBool:
    cond = conv(f)
    cond.inParens = false
    lit = true
  else:
    bad = "the condition of \\mapsto is written in square brackets, as it is true or false: " &
          "[x > 2] \\mapsto (V) (a truth value written alone may be in parentheses, (\\top) " &
          "\\mapsto (V))."
  let tParens = t.kind == JObject and t{"_type"}.getStr == "Parens"
  if bad.len == 0 and not (t.kind == JObject and (t{"in_parens"}.getBool or tParens)):
    bad = "the value of \\mapsto is written in parentheses right after it, [S] \\mapsto (V), " &
          "and a \\mapsto followed by more is in parentheses itself: ([S] \\mapsto (V)) " &
          "\\rightarrowtriangle W."
  if bad.len > 0:
    result = unsupported("\\mapsto")
    result.refusal = bad
    return
  let v = if tParens: conv(t["expr"]) else: conv(t)
  if v != nil: v.inParens = false
  result = Node(kind: nWhen, whenParens: lit).withKids(cond, v)

proc varStmt(name, varType: string; body: JsonNode): Stmt =
  if varType == "template":
    return Stmt(kind: sVar, name: name, varType: varType, body: conv(body), isTemplate: true)
  Stmt(kind: sVar, name: name, varType: varType, body: conv(body))

proc paramName(p: JsonNode): string =
  if p.kind == JString: return p.getStr
  case p{"_type"}.getStr
  of "StyledVar": styledName(p)
  else: p{"name"}.getStr

proc stmtOf(s: JsonNode): Stmt =
  case s{"_type"}.getStr
  of "VarDef":
    result = varStmt(s["name"].getStr, s{"var_type"}.getStr, s["value"])
  of "FuncDef":
    var params, types: seq[string]
    for p in elemsOf(s{"parameters"}): params.add paramName(p)
    for ty in elemsOf(s{"arg_types"}): types.add ty.getStr
    result = Stmt(kind: sFunc, fnName: s["name"].getStr, params: params, paramTypes: types,
                  fnBody: conv(s["body"]), returnType: s{"return_type"}.getStr("f64"))
  of "OutputStmt":
    result = Stmt(kind: sOutput)
    for e in elemsOf(s{"expressions"}):
      result.exprs.add conv(e)
    for t in elemsOf(s{"shown"}):
      result.shown.add t.getStr
  of "DescribeStmt":
    let tr = s{"trait"}
    if s{"order"} != nil and s{"order"}.kind == JObject and tr != nil and tr.kind == JObject:
      let o = s["order"]
      o["order_row"] = %true
      var rows = newJArray()
      rows.add o
      for r in elemsOf(tr{"statements"}): rows.add r
      tr["statements"] = rows
    notInRows(s)
    result = Stmt(kind: sDescribe, describe: s)
  of "TokenDef":
    result = Stmt(kind: sTokens)
    for nm in elemsOf(s{"names"}): result.tokenNames.add nm.getStr
  of "DataStmt":
    result = Stmt(kind: sData, dataOp: s{"operation"}.getStr, dataName: s{"name"}.getStr, dataFile: s{"file"}.getStr)
  else:
    result = Stmt(kind: sSystem, sysName: s{"name"}.getStr, sysJson: s)

proc seedOf(s: JsonNode; seed: var uint64; problem: var string): bool =
  if s{"_type"}.getStr != "ConfigStmt" or s{"operation"}.getStr != "seed": return false
  let v = s{"value"}
  if v.kind == JInt and v.getBiggestInt >= 0:
    seed = uint64(v.getBiggestInt)
  else:
    problem = "seed(N) takes a whole number, 0 or more; it was given " & $v & "."
  true

proc toProgram*(root: JsonNode): Program =
  var seed: uint64
  var seedProblem = ""
  var all: seq[JsonNode]
  for s in elemsOf(root{"statements"}):
    if seedOf(s, seed, seedProblem): result.seeds.add seed
    else: all.add s
  if seedProblem.len > 0:
    result.graphProblem = seedProblem
    return
  if result.seeds.len > 1:
    result.graphProblem = "The program sets the random numbers' seed " & $result.seeds.len &
      " times (seed(N)): which one holds would depend on which comes last, and a program means the same in whatever " &
          "order its parts are written. Set it once."
    return
  programFunctions.clear()
  programValues.clear()
  for s in all:
    case s{"_type"}.getStr
    of "FuncDef", "SystemDef": programFunctions.incl s{"name"}.getStr
    of "VarDef": programValues.incl s{"name"}.getStr
    else: discard
  let g = statementGraph(all)
  if g.error.len > 0:
    result.graphProblem = g.error
    return
  for i in g.order:
    result.stmts.add stmtOf(all[i])
    result.stmtKeys.add $all[i]
  for i in g.unused:
    result.unused.add stmtOf(all[i])
  result.graph = g.deps
proc outputHeading*(prog: Program; k: int): string =
  result = "Output " & $(k + 1) & ":"
  for st in prog.stmts:
    if st.kind == sOutput and k < st.shown.len:
      result.add " " & st.shown[k]
      return
