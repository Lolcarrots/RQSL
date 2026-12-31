import std/[sequtils, tables, json, strutils, options, math, sets, atomics]
import values, bullet

type
  TraitKind* = enum
    trStr
    trCompare
    trRow
    trParams
    trLiteral
    trCount
    trCharCount
    trNever
    trNotRead
    trDist
    trRelation
    trMember

  Trait* = ref object
    case kind*: TraitKind
    of trStr:
      s*: string
      grp*: int
    of trCompare, trRow: j*: JsonNode
    of trParams: params*: seq[string]
    of trLiteral: lit*: string
    of trMember:
      mj*: JsonNode
      neg*: bool
      about*: string
      marks*: bool
    of trDist:
      dist*: Value
    of trCount, trCharCount:
      countTok*: string
      cbounds*: seq[tuple[op: string, n: float64]]
      lbounds*: seq[tuple[op: string, j: JsonNode, toks: seq[string]]]
    of trNever, trNotRead:
      why*: string
    of trRelation:
      relJ*: JsonNode
      relToks*: seq[string]
      relMay*: seq[string]

  TraitEnv* = ref object
    traits*: Table[string, seq[Trait]]
    parent*: TraitEnv
    tokenNames*: HashSet[string]
    counts*: Table[pointer, Trait]
    descs*: TableRef[string, seq[JsonNode]]

  Grant* = enum
    grNever
    grSometimes
    grAlways

  TCtx* = object
    te*: TraitEnv
    lookupVar*: proc (name: string): Value
    evalIn*: proc (captured: string; j: JsonNode): bool
    evalJ*: proc (j: JsonNode): Value
    evalBound*: proc (j: JsonNode; name: string; v: Value): Value
    memberVal*: proc (x, s: Value): bool
    evalBinds*: proc (j: JsonNode; binds: seq[(string, Value)]): Value

  Captures* = Table[string, Value]

proc newTraitEnv*(parent: TraitEnv = nil): TraitEnv = TraitEnv(parent: parent)

var traitReadHook*: proc (name: string) {.nimcall.} = nil

proc lookupTraits*(te: TraitEnv; name: string): Option[seq[Trait]] =
  var e = te
  while e != nil:
    if name in e.traits:
      if e.parent.isNil and traitReadHook != nil: traitReadHook(name)
      return some(e.traits[name])
    e = e.parent
  none(seq[Trait])

proc tstr*(s: string; grp = 0): Trait = Trait(kind: trStr, s: s, grp: grp)

const lenPrefix* = "\x01len:"
proc lenKey*(name: string): string = lenPrefix & name

proc jt*(n: JsonNode): string =
  if n.isNil or n.kind != JObject: "" else: n{"_type"}.getStr

proc jop*(n: JsonNode): string =
  if n.isNil or n.kind != JObject: "" else: n{"op"}.getStr

proc jget*(n: JsonNode; key: string): JsonNode =
  if n.isNil or n.kind != JObject: return nil
  n.getOrDefault(key)

proc unwrapParensJ*(n: JsonNode): JsonNode =
  result = n
  while jt(result) == "Parens":
    result = result.jget("expr")

proc extractJsonName*(node: JsonNode): string =
  case jt(node)
  of "Symbol": node{"name"}.getStr
  of "StyledVar":
    let style = node{"style"}.getStr
    let name = node{"name"}.getStr
    if style != "": "\\" & style & "{" & name & "}" else: name
  of "RevScanDir":
    if node.hasKey("expr"): extractJsonName(node["expr"]) else: ""
  else: ""

proc extractBareName*(node: JsonNode): string =
  case jt(node)
  of "Symbol", "StyledVar": node{"name"}.getStr
  of "StringLiteral": node{"value"}.getStr
  of "RevScanDir":
    if node.hasKey("expr"): extractBareName(node["expr"]) else: ""
  else: ""

proc hasOwnName*(describe: JsonNode): bool = describe{"trait"}{"_type"}.getStr == "Constraints"

proc isTable*(describe: JsonNode): bool = hasOwnName(describe) and not describe{"one_line"}.getBool

proc describedAs*(describe: JsonNode): string =
  if describe{"evaluator"}.getBool: "an evaluator"
  elif isTable(describe): "a table"
  else: "a description with a name"

proc ownTokens*(describe: JsonNode): seq[string] =
  if isTable(describe): return
  var rows = @[describe{"trait"}]
  if hasOwnName(describe): rows = describe{"trait"}{"statements"}.getElems
  else: result.add describe{"name"}.getStr
  for row in rows:
    if row{"_type"}.getStr == "RelOp" and row{"left"} != nil and
       row{"left"}{"_type"}.getStr in ["Symbol", "StyledVar"]:
      let t = extractJsonName(row{"left"})
      if t.len > 0 and t notin result: result.add t

proc isClass*(s: string): bool =
  s in ["Int", "Word", "Float", "f64", "Hex", "Alpha", "Space", "Tab", "Whitespace", "Newline",
        "Lower", "Upper", "Punct", "Alone",
        "String", "Graph", "Bool", "Distribution", "List", "System", "Originator"]

proc traitStrs*(te: TraitEnv; name: string): seq[string] =
  let t = te.lookupTraits(name)
  if t.isSome:
    for v in t.get:
      if v.kind == trStr: result.add v.s

proc isPositionAssertion*(te: TraitEnv; name: string): Option[string] =
  let ident = "IdentBoundary"
  for s in traitStrs(te, name):
    if s in [ident, "StartOfLine", "EndOfLine"]: return some(s)
  none(string)

proc getContentTraits*(te: TraitEnv; name: string): seq[string] =
  for s in traitStrs(te, name):
    if isClass(s):
      let norm = if s == "f64": "Float" else: s
      if norm notin result: result.add norm
    elif s.startsWith("Lit:"):
      if s notin result: result.add s

proc contentGroups*(te: TraitEnv; name: string): seq[seq[string]] =
  let t = te.lookupTraits(name)
  if t.isNone: return
  var ids: seq[int]
  for v in t.get:
    if v.kind != trStr: continue
    if not isClass(v.s) and not v.s.startsWith("Lit:"): continue
    let spec = if v.s == "f64": "Float" else: v.s
    let k = ids.find(v.grp)
    if k < 0:
      ids.add v.grp
      result.add @[spec]
    elif spec notin result[k]:
      result[k].add spec

proc isDigitChar(c: char): bool = c in {'0'..'9'}
proc isIdentChar*(c: char): bool = c in {'a'..'z', 'A'..'Z', '0'..'9', '_'}

proc isIdentBoundary*(input: string; pos: int): bool =
  let before = if pos == 0: false else: isIdentChar(input[pos - 1])
  let after = if pos >= input.len: false else: isIdentChar(input[pos])
  before != after

proc floatPartsOK*(run: string): bool =
  var any = false
  var pointInRun = false
  for i, ch in run:
    if ch == '.':
      if i == 0 or i == run.len - 1 or run[i - 1] notin {'0'..'9'} or run[i + 1] notin {'0'..'9'}:
        return false
      if pointInRun: return false
      pointInRun = true
      any = true
    elif ch notin {'0'..'9'}:
      pointInRun = false
  any

const aloneNot* = {' ', '\t', '\n', '\r', '\v', '\f'}

const punctChars* = {'!', '"', '#', '$', '%', '&', '\'', '(', ')', '*', '+', ',', '-', '.', '/',
                    ':', ';', '<', '=', '>', '?', '@', '[', '\\', ']', '^', '_', '`', '{', '|',
                    '}', '~'}

proc captureWithTrait*(input: string; cursor: int; traitName: string): string =
  var endPos = cursor
  let limit = input.len
  if traitName.startsWith("Lit:"):
    let lit = traitName[4 .. ^1]
    if lit.len > 0 and cursor + lit.len <= limit and input[cursor ..< cursor + lit.len] == lit:
      return lit
    return ""
  case traitName
  of "Int":
    if endPos + 1 < limit and input[endPos] == '-' and isDigitChar(input[endPos + 1]): endPos.inc
    while endPos < limit and isDigitChar(input[endPos]): endPos.inc
  of "Word":
    let wordSet = {'a'..'z', 'A'..'Z'}
    while endPos < limit and input[endPos] in wordSet: endPos.inc
  of "Lower":
    while endPos < limit and input[endPos] in {'a'..'z'}: endPos.inc
  of "Upper":
    while endPos < limit and input[endPos] in {'A'..'Z'}: endPos.inc
  of "Punct":
    while endPos < limit and input[endPos] in punctChars: endPos.inc
  of "Alone":
    while endPos < limit and input[endPos] notin aloneNot: endPos.inc
  of "Float", "f64":
    if endPos < limit and input[endPos] in {'+', '-'}: endPos.inc
    let digitsStart = endPos
    while endPos < limit and isDigitChar(input[endPos]): endPos.inc
    var whole = false
    if endPos > digitsStart and endPos < limit and input[endPos] == '.':
      let fracStart = endPos + 1
      var k = fracStart
      while k < limit and isDigitChar(input[k]): k.inc
      if k > fracStart:
        endPos = k
        whole = true
    if not whole:
      endPos = cursor
    elif endPos < limit and input[endPos] in {'e', 'E'}:
      let expStart = endPos
      endPos.inc
      if endPos < limit and input[endPos] in {'+', '-'}: endPos.inc
      let expDigitStart = endPos
      while endPos < limit and isDigitChar(input[endPos]): endPos.inc
      if endPos == expDigitStart: endPos = expStart
  of "Alpha":
    while endPos < limit and input[endPos] in {'a'..'z', 'A'..'Z'}: endPos.inc
  of "Hex":
    while endPos < limit and input[endPos] in {'0'..'9', 'a'..'f', 'A'..'F'}: endPos.inc
  of "Space":
    if endPos < limit and input[endPos] == ' ': endPos.inc
  of "Tab":
    while endPos < limit and input[endPos] == '\t': endPos.inc
  of "Whitespace":
    while endPos < limit and input[endPos] in {' ', '\t', '\r'}: endPos.inc
  of "Newline":
    if endPos < limit and input[endPos] == '\r': endPos.inc
    if endPos < limit and input[endPos] == '\n': endPos.inc
  of "String":
    if cursor == 0: endPos = limit
  of "Graph", "Bool", "Distribution", "List", "System", "Originator":
    discard
  else: discard
  input[cursor ..< endPos]

proc violatesComparisonTrait*(te: TraitEnv; captured, name: string): bool =
  let items = te.lookupTraits(name).get(@[])
  let asText = items.anyIt(it.kind == trLiteral)
  for item in items:
    if item.kind != trCompare: continue
    let op = jop(item.j)
    let right = item.j{"right"}
    if jt(right) == "StringLiteral":
      if op == "\\neq":
        if captured == right{"value"}.getStr: return true
      elif op != "=" or captured != right{"value"}.getStr: return true
      continue
    if asText and op notin ["=", "\\neq"]: return true
    var x = 0.0
    try: x = parseFloat(captured)
    except ValueError:
      if op == "\\neq": continue
      return true
    let y = right{"value"}.getFloat
    let holds = case op
                of "<": x < y
                of ">": x > y
                of "\\leq", "\\le": x <= y
                of "\\geq", "\\ge": x >= y
                of "=": x == y
                else: x != y
    if not holds: return true
  false

proc spliceText*(v: Value): string =
  if v.isNil: display(v)
  elif v.templateIn != nil:
    fail(templateAsText("An action's value is put in the text", v.templateIn.shownTemplate))
  elif v.kind == vkFloat: plainFloat(v.f)
  elif v.kind == vkNone: ""
  else: display(v)

proc resolveTraitToLiteral*(c: TCtx; name: string): Option[string] =
  let t = c.te.lookupTraits(name)
  if t.isNone: return none(string)
  for v in t.get:
    if v.kind == trLiteral: return some(v.lit)
    if v.kind == trStr and v.s == "Space" and t.get.allIt(it == v or it.kind != trStr or it.grp != v.grp):
      return some(" ")
  none(string)

proc textOf*(v: Value): string =
  case v.kind
  of vkStr: v.s
  of vkInt: $v
  of vkFloat: plainFloat(v.f)
  else: ""

proc mergeNodeParts(n: JsonNode): tuple[isMerge: bool, left, right: JsonNode] =
  let node = unwrapParensJ(n)
  if node.isNil: return (false, nil, nil)
  if jt(node) == "LogicOp" and jop(node) == "\\merge":
    return (true, node.jget("left"), node.jget("right"))
  (false, nil, nil)

proc sameWritten(a, b: JsonNode): bool =
  proc bare(j: JsonNode): JsonNode =
    let u = unwrapParensJ(j)
    case u.kind
    of JObject:
      result = newJObject()
      for k, v in u:
        if k notin ["in_parens", "written_parens"]: result[k] = bare(v)
    of JArray:
      result = newJArray()
      for v in u: result.add bare(v)
    else: result = u
  $bare(a) == $bare(b)

proc oneMerge*(j: JsonNode): JsonNode =
  if j.isNil: return j
  case j.kind
  of JObject:
    if isAccess(j) and namesSome(j): return someOf(j)
    var o = newJObject()
    for k, v in j: o[k] = oneMerge(v)
    let (isMerge, l, r) = mergeNodeParts(o)
    if isMerge and sameWritten(l, r): return l
    o
  of JArray:
    var a = newJArray()
    for v in j: a.add oneMerge(v)
    a
  else: j

proc emptyName*(n: string): bool = n == "\\varnothing"

const valueKinds* = ["Number", "UnaryMinus", "Boolean",
                    "FuncCall", "Fraction", "Sqrt", "NthRoot", "Subscript", "Abs", "Floor",
                    "Ceiling", "RoundNearest", "Factorial", "Binomial", "Cardinality", "Sum",
                    "Product", "Cases"]

const positionTypes* = ["IdentBoundary", "StartOfLine", "EndOfLine"]

proc unsharedForm*(j: JsonNode): tuple[ok: bool, marks: seq[string]] =
  var u = unwrapParensJ(j)
  var marks: seq[string]
  var seen = 0
  while seen < 2:
    if jt(u) == "BinOp" and jop(u) == "^":
      let sup = unwrapParensJ(u{"right"})
      if jt(sup) != "Symbol" or sup{"name"}.getStr != "\\texttt{Distinct}": return
      if "Unshared:Distinct" in marks: return
      marks.add "Unshared:Distinct"
      u = unwrapParensJ(u{"left"})
    elif jt(u) == "Subscript":
      let sub = unwrapParensJ(u{"subscript"})
      if jt(sub) != "Symbol" or sub{"name"}.getStr != "\\texttt{Consumes}": return
      if "Unshared:Consumes" in marks: return
      marks.add "Unshared:Consumes"
      u = unwrapParensJ(u{"base"})
    else: break
    inc seen
  if marks.len > 0 and jt(u) == "StringLiteral" and not u{"text"}.getBool and
     u{"value"}.getStr == "Unshared":
    return (true, marks)

proc isMark*(j: JsonNode): bool =
  let u = unwrapParensJ(j)
  (jt(u) == "StringLiteral" and not u{"text"}.getBool and u{"value"}.getStr == "Unshared") or
    (jt(u) in ["Subscript", "BinOp"] and unsharedForm(u).ok)

proc holdsMark*(j: JsonNode): bool =
  if j.isNil: return false
  case j.kind
  of JObject:
    if isMark(j): return true
    for _, v in j:
      if holdsMark(v): return true
  of JArray:
    for v in j:
      if holdsMark(v): return true
  else: discard

type Sharing* = tuple[unshared, differ, consume: bool]

const sharings*: array[5, Sharing] = [(false, false, false), (true, false, false), (true, true, false),
                                      (true, false, true), (true, true, true)]

var sharing* {.threadvar.}: Table[string, Sharing]
var aboutMark* {.threadvar.}: string

proc markHolds*(j: JsonNode): bool =
  if aboutMark notin sharing: return true
  let s = sharing[aboutMark]
  result = s.unshared
  for m in unsharedForm(j).marks:
    if not (if m == "Unshared:Distinct": s.differ else: s.consume): return false

proc markGiven*(j: JsonNode; neg = false): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "Not": markGiven(u{"expr"}, not neg)
  of "LogicOp": markGiven(u{"left"}, neg) or markGiven(u{"right"}, neg)
  else: not neg and isMark(u)

proc choiceAside(j: JsonNode): bool =
  let u = unwrapParensJ(j)
  jt(u) == "LogicOp" and (choiceAside(u{"left"}) or choiceAside(u{"right"})) or isMark(u) or
    (jt(u) == "StringLiteral" and not u{"text"}.getBool and u{"value"}.getStr in positionTypes)

proc needsMember*(r: JsonNode): bool =
  if r.isNil or r.kind != JObject: return false
  case jt(r)
  of "Parens": needsMember(r{"expr"})
  of "LogicOp":
    jop(r) in ["\\merge", "\\land"] or
      (jop(r) in ["\\oplus", "\\lor"] and
       (needsMember(r{"left"}) or needsMember(r{"right"}) or
        choiceAside(r) or jt(unwrapParensJ(r{"left"})) == "RelOp" or jt(unwrapParensJ(r{"right"})) == "RelOp"))
  of "Set", "Tuple": true
  of "StringLiteral": r{"text"}.getBool and r{"value"}.getStr.len == 0
  of "Symbol", "StyledVar", "BinOp", "Finv", "Not", "Bullet", "SquareBracket": true
  else: isAccess(r) or jt(r) in valueKinds

proc orExact*(n: JsonNode): bool =
  proc leaves(n: JsonNode; acc: var seq[JsonNode]) =
    let u = unwrapParensJ(n)
    if jt(u) == "LogicOp":
      leaves(u{"left"}, acc)
      leaves(u{"right"}, acc)
    else: acc.add u
  let u = unwrapParensJ(n)
  case jt(u)
  of "StringLiteral": true
  of "LogicOp":
    case jop(u)
    of "\\lor", "\\land": orExact(u{"left"}) and orExact(u{"right"})
    of "\\oplus":
      if not (orExact(u{"left"}) and orExact(u{"right"})): return false
      var ls: seq[JsonNode]
      leaves(u, ls)
      var seen: seq[string]
      for l in ls:
        if not (jt(l) == "StringLiteral" and l{"text"}.getBool): return false
        let v = l{"value"}.getStr
        if v in seen: return false
        seen.add v
      true
    else: false
  else: false

proc nameJson(name: string): JsonNode =
  if name.len > 3 and name[0] == '\\' and name[^1] == '}':
    let b = name.find('{')
    if b > 1:
      return %*{"_type": "StyledVar", "style": name[1 ..< b], "name": name[b + 1 .. ^2]}
  %*{"_type": "Symbol", "name": name}

proc isTemplateJ*(j: JsonNode): bool = jt(j) == "Tuple" and j{"template"}.getBool

var relGen*: Atomic[int]

proc typeSpecs(j: JsonNode): seq[string] =
  let u = unwrapParensJ(j)
  if jt(u) == "LogicOp":
    for sv in typeSpecs(u{"left"}) & typeSpecs(u{"right"}):
      if sv notin result: result.add sv
  else:
    let v = u{"value"}.getStr
    result.add(if u{"text"}.getBool: "Lit:" & v else: v)

proc relationLogic*(n: JsonNode): tuple[ok: bool, target: string, rhs: JsonNode] =
  let u = unwrapParensJ(n)
  case jt(u)
  of "RelOp":
    let op = jop(u)
    if op notin ["\\in", "\\notin"]: return
    let t = extractJsonName(u{"left"})
    if t.len == 0 or jt(u{"left"}) notin ["Symbol", "StyledVar"]: return
    if op == "\\in": return (true, t, u{"right"})
    (true, t, %*{"_type": "Not", "expr": u{"right"}})
  of "LogicOp":
    let op = jop(u)
    if op notin ["\\oplus", "\\lor", "\\land", "\\merge"]: return
    let l = relationLogic(u{"left"})
    let r = relationLogic(u{"right"})
    if not (l.ok and r.ok) or l.target != r.target: return
    (true, l.target, %*{"_type": "LogicOp", "op": op, "left": l.rhs, "right": r.rhs})
  else: return

var groupSeq: Atomic[int]
proc nextGroup(): int =
  groupSeq.fetchAdd(1) + 1

const cmpOps = ["<", ">", "\\leq", "\\geq", "\\le", "\\ge"]
const countOps = ["<", ">", "\\leq", "\\geq", "\\le", "\\ge", "=", "\\neq"]

proc flipOp(op: string): string =
  case op
  of "<": ">"
  of ">": "<"
  of "\\leq", "\\le": "\\geq"
  of "\\geq", "\\ge": "\\leq"
  else: op

type Chain = tuple[terms: seq[JsonNode], ops: seq[string]]

proc chainOf*(j: JsonNode; ops: openArray[string]; inner = false): Chain =
  if jt(j) == "RelOp" and jop(j) in ops and not (inner and j{"in_parens"}.getBool):
    let l = chainOf(j{"left"}, ops, true)
    let r = chainOf(j{"right"}, ops, true)
    result.terms = l.terms & r.terms
    result.ops = l.ops & @[jop(j)] & r.ops
  else:
    result.terms = @[j]

proc boundsAround(ch: Chain; i: int): seq[tuple[op: string, other: JsonNode]] =
  if i > 0: result.add (flipOp(ch.ops[i - 1]), ch.terms[i - 1])
  if i + 1 < ch.terms.len: result.add (ch.ops[i], ch.terms[i + 1])

proc isTokenName*(te: TraitEnv; nm: string): bool =
  var e = te
  while e != nil:
    if nm in e.tokenNames: return true
    e = e.parent
  false

proc tokenIn(te: TraitEnv; j: JsonNode): string =
  if j.isNil: return ""
  case j.kind
  of JObject:
    let nm = extractJsonName(j)
    if nm.len > 0 and jt(j) in ["Symbol", "StyledVar"] and isTokenName(te, nm): return nm
    for k, v in j:
      let r = tokenIn(te, v)
      if r.len > 0: return r
  of JArray:
    for v in j:
      let r = tokenIn(te, v)
      if r.len > 0: return r
  else: discard
  ""

proc never*(why: string): Trait = Trait(kind: trNever, why: why)

proc tokensIn*(te: TraitEnv; j: JsonNode; into: var seq[string]) =
  if j.isNil: return
  case j.kind
  of JObject:
    if jt(j) == "CharLen":
      let t = extractJsonName(j{"expr"})
      if t.len > 0 and isTokenName(te, t) and lenKey(t) notin into: into.add lenKey(t)
      return
    let nm = extractJsonName(j)
    if nm.len > 0 and jt(j) in ["Symbol", "StyledVar"] and isTokenName(te, nm) and nm notin into:
      into.add nm
    for k, v in j:
      if k == "right" and j.hasKey("capture"):
        var named: seq[string]
        tokensIn(te, v, named)
        for x in named:
          if x.startsWith(lenPrefix) and x notin into: into.add x
      else: tokensIn(te, v, into)
  of JArray:
    for v in j: tokensIn(te, v, into)
  else: discard

proc relationOf(te: TraitEnv; rel: JsonNode): Trait =
  var toks: seq[string]
  tokensIn(te, rel, toks)
  discard relGen.fetchAdd(1)
  var may: seq[string]
  proc walk(j: JsonNode) =
    if j.isNil: return
    case j.kind
    of JObject:
      if j.hasKey("capture"):
        var named: seq[string]
        tokensIn(te, j{"right"}, named)
        for x in named:
          if x notin toks and x notin may: may.add x
      for k, v in j: walk(v)
    of JArray:
      for v in j: walk(v)
    else: discard
  walk(rel)
  Trait(kind: trRelation, relJ: rel, relToks: toks, relMay: may)

const claimOps* = ["\\ni", "\\subset", "\\subseteq", "\\supset", "\\supseteq"]

proc isRelation(j: JsonNode): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "SquareBracket": isRelation(u{"content"})
  of "TypedAs": isRelation(u{"expr"})
  of "Not": isRelation(u{"expr"})
  of "LogicOp":
    jop(u) in ["\\lor", "\\oplus", "\\land"] and isRelation(u{"left"}) and isRelation(u{"right"})
  of "RelOp":
    jop(u) in cmpOps or jop(u) in claimOps or jop(u) in ["=", "\\neq", "\\in", "\\notin"]
  else: false

proc asRelation(te: TraitEnv; j: JsonNode): JsonNode =
  case j.kind
  of JObject:
    result = newJObject()
    for k, v in j: result[k] = asRelation(te, v)
    if jt(j) == "RelOp" and jop(j) in ["\\in", "\\notin"] and isTokenName(te, extractJsonName(j{"left"})) and
       jt(j{"left"}) in ["Symbol", "StyledVar"]:
      result["capture"] = %*{"_type": "CharLen", "expr": j["left"]}
  of JArray:
    result = newJArray()
    for v in j: result.add asRelation(te, v)
  else: result = j

proc comparisonTrait(te: TraitEnv; name, op: string; other: JsonNode;
                     evalJson: proc (j: JsonNode): Value): Trait =
  let rel = %*{"_type": "RelOp", "op": op, "left": nameJson(name), "right": other}
  if jt(other) in ["Number", "StringLiteral"]: return Trait(kind: trCompare, j: rel)
  let tok = tokenIn(te, other)
  if tok.len > 0:
    return relationOf(te, rel)
  let v = evalJson(other)
  var side: JsonNode
  case v.kind
  of vkInt:
    if v.isBig: side = %*{"_type": "Number", "value": toFloat(v)}
    else: side = %*{"_type": "Number", "value": v.i}
  of vkFloat: side = %*{"_type": "Number", "value": v.f}
  of vkStr: side = %*{"_type": "StringLiteral", "value": v.s, "text": true}
  else:
    return never(name & " " & op & " " & v.oldKindName & ": no text is compared with " &
                 v.oldKindName)
  rel["right"] = side
  Trait(kind: trCompare, j: rel)

var readAsValues {.threadvar.}: seq[string]

proc processDescribe*(te: TraitEnv; stmt: JsonNode; evalJson: proc (j: JsonNode): Value)

proc countOf*(te: TraitEnv; name: string; c: JsonNode;
             evalJson: proc (j: JsonNode): Value): Trait =
  let ch = chainOf(c, countOps)
  var at = -1
  for i, t in ch.terms:
    let u = unwrapParensJ(t)
    if jt(u) == "Cardinality" or
       (jt(u) == "StringLiteral" and not u{"text"}.getBool and u{"value"}.getStr == "CharCount"):
      at = i
  if at < 0 or ch.ops.len == 0:
    return never("the description of " & name & " does not compare it with anything")
  var bounds: seq[tuple[op: string, n: float64]]
  var lbounds: seq[tuple[op: string, j: JsonNode, toks: seq[string]]]
  for b in boundsAround(ch, at):
    var found: seq[string]
    tokensIn(te, b.other, found)
    for tok in found:
      if not tok.startsWith(lenPrefix) and tok notin readAsValues:
        return Trait(kind: trNotRead, why: "The description of " & name & " compares a count " &
          "with what the token " & tok & " captures: a count is compared with a number, or with " &
          "a token's character count, \\l_{" & tok & "}.")
    if found.len > 0:
      lbounds.add (b.op, b.other, found)
      continue
    let v = evalJson(b.other)
    if not v.isNumeric: return never("a count compared with " & v.oldKindName)
    bounds.add (b.op, toFloat(v))
  let subj = unwrapParensJ(ch.terms[at])
  if jt(subj) == "StringLiteral":
    return Trait(kind: trCharCount, countTok: "", cbounds: bounds, lbounds: lbounds)
  let e = unwrapParensJ(subj{"expr"})
  var y = extractJsonName(e)
  if jt(e) notin ["Symbol", "StyledVar"] or not isTokenName(te, y):
    y = "#count(" & $e & ")"
    if y notin te.traits:
      var rhs = e
      if jt(e) notin ["StringLiteral", "LogicOp", "Parens", "Set", "Bullet", "SomeOf"] and not namesSome(e):
        let v = evalJson(e)
        if v.kind != vkStr:
          return never("the description of " & name & " counts copies of " & v.oldKindName &
                       ", which no text is made of")
        rhs = %*{"_type": "StringLiteral", "value": v.s, "text": true}
      processDescribe(te, %*{"_type": "DescribeStmt", "name": y,
                             "trait": {"_type": "RelOp", "op": "\\in",
                                       "left": {"_type": "Symbol", "name": y}, "right": rhs}},
                      evalJson)
  Trait(kind: trCount, countTok: y, cbounds: bounds, lbounds: lbounds)

proc countsIn*(te: TraitEnv; name: string; mj: JsonNode;
              evalJson: proc (j: JsonNode): Value): JsonNode =
  proc walk(j: JsonNode) =
    if j.isNil: return
    case j.kind
    of JObject:
      if jt(j) == "RelOp" and jop(j) in countOps:
        for t in chainOf(j, countOps).terms:
          let u = unwrapParensJ(t)
          if jt(u) == "Cardinality" or
             (jt(u) == "StringLiteral" and not u{"text"}.getBool and u{"value"}.getStr == "CharCount"):
            te.counts[cast[pointer](j)] = countOf(te, name, j, evalJson)
            return
      for _, v in j: walk(v)
    of JArray:
      for v in j: walk(v)
    else: discard
  walk(mj)
  mj

proc holdsBullet*(j: JsonNode): bool =
  if j.isNil: return false
  case j.kind
  of JObject:
    if jt(j) == "Bullet": return true
    for _, v in j:
      if holdsBullet(v): return true
  of JArray:
    for v in j:
      if holdsBullet(v): return true
  else: discard

proc memberTrait(te: TraitEnv; name: string; j: JsonNode; evalJson: proc (j: JsonNode): Value;
                 neg = false): Trait =
  Trait(kind: trMember, mj: countsIn(te, name, oneMerge(j), evalJson), neg: neg,
        about: (if holdsBullet(j): name else: ""), marks: holdsMark(j))

proc rowCondition*(te: TraitEnv; row: JsonNode; params: seq[string];
                   evalJson: proc (j: JsonNode): Value): tuple[isCond, holds: bool; inner: JsonNode] =
  if row.isNil or row.kind != JObject or jt(row) != "DirectedEdge" or jop(row) != "\\mapsto":
    return (false, false, nil)
  result.isCond = true
  result.inner = row{"to"}
  let f = row{"from"}
  var names: seq[string]
  proc walk(j: JsonNode) =
    if j.isNil: return
    case j.kind
    of JObject:
      if jt(j) in ["Symbol", "StyledVar"]:
        let nm = if jt(j) == "StyledVar": "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
                 else: j{"name"}.getStr
        names.add nm
      for k, v in j: walk(v)
    of JArray:
      for v in j: walk(v)
    else: discard
  walk(f)
  for nm in names:
    if nm in params and not isTokenName(te, nm): return
  let v = evalJson(f)
  if v.isNil or v.kind != vkBool:
    fail("A description's row [S] \\mapsto (ROW) holds where S is true: S is true or false, " &
         "and this one is " & (if v.isNil: "nothing" else: display(v)) & ".")
  result.holds = v.b

proc processDescribe*(te: TraitEnv; stmt: JsonNode; evalJson: proc (j: JsonNode): Value) =
  let name = stmt["name"].getStr
  let traitJson = stmt.getOrDefault("trait")
  var params: seq[string]
  if stmt.hasKey("params"):
    for p in stmt["params"]: params.add p.getStr
  if traitJson.isNil or traitJson.kind != JObject: return
  var rows = @[traitJson]
  if jt(traitJson) == "Constraints":
    rows = traitJson{"statements"}.getElems.filterIt(it.kind != JNull)
    let own = addr te.traits.mgetOrPut(name, @[])
    if params.len > 0: own[].add Trait(kind: trParams, params: params)
    for row in rows: own[].add Trait(kind: trRow, j: row)
  type Pair = tuple[target: string, trait: Trait]
  proc extractTargetName(side: JsonNode): string =
    case jt(side)
    of "StyledVar": "\\" & side{"style"}.getStr & "{" & side{"name"}.getStr & "}"
    of "Symbol": side{"name"}.getStr
    else: ""
  proc notReadRow(node: JsonNode; row: int; results: var seq[Pair]) =
    var toks: seq[string]
    proc walk(j: JsonNode) =
      if j.isNil: return
      case j.kind
      of JObject:
        let nm = extractTargetName(j)
        if nm.len > 0 and isTokenName(te, nm) and nm notin toks: toks.add nm
        for k, v in j: walk(v)
      of JArray:
        for v in j: walk(v)
      else: discard
    walk(node)
    for nm in toks:
      results.add (target: nm, trait: Trait(kind: trNotRead,
        why: "The description " & name & ", row " & $row & ", relates " & nm & " to " &
             "something else: a row says what a token is on its own, as NAME > 3 or " &
             "NAME \\in \\textsf{Int}."))
  proc relationRow(node0: JsonNode; row: int; results: var seq[Pair]; ofValue = false) =
    let node = if ofValue: node0 else: asRelation(te, node0)
    var toks: seq[string]
    tokensIn(te, node, toks)
    if toks.len == 0:
      notReadRow(node, row, results)
      return
    results.add (target: toks[0], trait: relationOf(te, node))
  proc fixedClaim(node: JsonNode; results: var seq[Pair]): bool =
    var toks: seq[string]
    tokensIn(te, node, toks)
    if toks.len > 0: return false
    let v = try: evalJson(node)
            except RtError: nil
    if v.isNil or v.kind != vkBool or not v.b:
      for p in params:
        if isTokenName(te, p): toks.add p
      tokensIn(te, traitJson, toks)
      for nm in toks:
        if not nm.startsWith(lenPrefix):
          results.add (target: nm, trait: never("the description " & name & " has a row that is false"))
    true
  proc findAll(node: JsonNode; results: var seq[Pair]; row = 0) =
    let top = row > 0
    if node.isNil or node.kind == JNull: return
    if node.kind == JArray:
      for item in node: findAll(item, results)
      return
    if node.kind != JObject: return
    let nodeType = node.getOrDefault("_type").getStr
    if nodeType == "DirectedEdge" and jop(node) == "\\mapsto":
      let rc = rowCondition(te, node, params, evalJson)
      if rc.holds: findAll(rc.inner, results, row)
      return
    if nodeType == "RelOp" and jop(node) in ["\\Rsh", "\\Mapsto"]: return
    if nodeType == "SquareBracket" and top:
      if fixedClaim(node, results): return
      let claim = unwrapParensJ(node{"content"})
      proc inList(j: JsonNode): bool =
        let u = unwrapParensJ(j)
        if jt(u) in ["Tuple", "Set"]: return not isTemplateJ(u)
        if jt(u) notin ["Symbol", "StyledVar"] or isTokenName(te, extractJsonName(u)): return false
        let v = evalJson(u)
        v.kind == vkList and not v.isTemplate
      if jt(claim) in ["Symbol", "StyledVar", "FuncCall", "Cases", "BinOp"] or
         (jop(claim) in ["\\in", "\\notin"] and inList(claim{"right"})):
        relationRow(node, row, results, ofValue = true)
        return
    if nodeType in ["SquareBracket", "Parens"]:
      findAll(node{(if nodeType == "Parens": "expr" else: "content")}, results, row)
      return
    if nodeType == "TypedAs":
      let before = readAsValues
      for b in node{"bindings"}.getElems:
        if b{"type"}.getStr == tokenRole: continue
        readAsValues.add extractJsonName(b{"name"})
        let kind = relationOf(te, %*{"_type": "RelOp", "op": "\\in", "left": b{"name"},
                                     "right": {"_type": "StringLiteral", "value": b{"type"}}})
        results.add (target: extractJsonName(b{"name"}), trait: kind)
      findAll(node{"expr"}, results, row)
      readAsValues = before
      return
    if nodeType == "LogicOp" and jop(node) == "\\land":
      findAll(node{"left"}, results, row)
      findAll(node{"right"}, results, row)
      return
    if nodeType == "RelOp":
      let op = node.getOrDefault("op").getStr
      let links = chainOf(node, chainOps)
      if top and links.ops.len > 1:
        for i, link in links.ops:
          let pair = %*{"_type": "RelOp", "op": link, "left": links.terms[i], "right": links.terms[i + 1]}
          if not fixedClaim(pair, results): findAll(pair, results, row)
        return
      if op in claimOps and top:
        relationRow(node, row, results)
        return
      if op in cmpOps:
        let ch = chainOf(node, cmpOps)
        var any = false
        for i, t in ch.terms:
          let nm = extractTargetName(t)
          if nm.len == 0: continue
          any = true
          for b in boundsAround(ch, i):
            results.add (target: nm, trait: comparisonTrait(te, nm, b.op, b.other, evalJson))
        if not any and top: relationRow(node, row, results)
        return
      if op == "=":
        var any = false
        for sides in [(node{"left"}, node{"right"}), (node{"right"}, node{"left"})]:
          let nm = extractTargetName(sides[0])
          if nm.len == 0: continue
          any = true
          results.add (target: nm, trait: comparisonTrait(te, nm, "=", sides[1], evalJson))
        if not any and top: relationRow(node, row, results)
        return
      if op == "\\sim":
        results.add (target: extractTargetName(node{"left"}),
                     trait: Trait(kind: trDist, dist: evalJson(node{"right"})))
        return
      let isPositiveIn = op == "\\in"
      let isAnti = op in ["\\neq", "\\notin"]
      if isPositiveIn or isAnti:
        let targetName = extractTargetName(node.getOrDefault("left"))
        let right = node.getOrDefault("right")
        if targetName != "":
          var tv: Trait = nil
          let rg = nextGroup()
          if isPositiveIn and unsharedForm(right).ok:
            for m in @["Unshared"] & unsharedForm(right).marks:
              results.add (target: targetName, trait: tstr(m))
            return
          if op in ["\\in", "\\notin"] and needsMember(right):
            results.add (target: targetName, trait: memberTrait(te, targetName, right, evalJson, neg = op != "\\in"))
            return
          if isPositiveIn and jt(right) == "StringLiteral":
            let v = right{"value"}.getStr
            tv = if right{"text"}.getBool: Trait(kind: trLiteral, lit: v)
                 elif v == "CharCount": never("\\textsf{CharCount} is a count, X \\in (\\textsf{CharCount} < 4)")
                 else: tstr(v, rg)
          elif isPositiveIn and jt(unwrapParensJ(right)) == "RelOp":
            tv = countOf(te, targetName, unwrapParensJ(right), evalJson)
          elif isPositiveIn and jt(right) in ["LogicOp", "Parens"]:
            for sv in typeSpecs(right):
              results.add (target: targetName, trait: tstr(sv, rg))
            if not orExact(right):
              results.add (target: targetName, trait: memberTrait(te, targetName, right, evalJson))
            return
          elif op == "\\neq": tv = comparisonTrait(te, targetName, op, right, evalJson)
          else: tv = memberTrait(te, targetName, right, evalJson, neg = not isPositiveIn)
          results.add (target: targetName, trait: tv)
        elif top:
          if op == "\\neq": relationRow(node, row, results)
          else: notReadRow(node, row, results)
        return
    if nodeType == "LogicOp" and
       node.getOrDefault("op").getStr in ["\\oplus", "\\lor", "\\merge"]:
      let rl = relationLogic(node)
      if rl.ok:
        results.add (target: rl.target, trait: memberTrait(te, rl.target, rl.rhs, evalJson))
        return
    if top and (nodeType == "Not" or
                (nodeType == "LogicOp" and jop(node) in ["\\lor", "\\oplus"])) and isRelation(node):
      relationRow(node, row, results)
      return
    for key, val in node:
      if val.kind == JObject: findAll(val, results)
      elif val.kind == JArray:
        for item in val: findAll(item, results)
  for k, row in rows:
    var pairs: seq[Pair]
    findAll(row, pairs, k + 1)
    for p in pairs: te.traits.mgetOrPut(p.target, @[]).add p.trait
