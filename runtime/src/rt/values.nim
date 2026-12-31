import std/[math, strutils]
import bignum

type
  ValueKind* = enum
    vkFloat, vkInt, vkBool, vkList, vkStr, vkNone, vkGraph, vkNumSet, vkToken, vkType, vkDist

  GNode* = object
    value*, id*: Value

  GEdge* = object
    src*, tgt*: string
    srcNode*, tgtNode*: GNode
    weight*: Value
    relOp*: string

  Value* = ref ValueObj
  ValueObj* = object
    single*: bool
    isTemplate*: bool
    templateName*: string
    isMatrix*: bool
    isMerge*: bool
    case kind*: ValueKind
    of vkFloat: f*: float64
    of vkInt:
      i*: int64
      isBig*: bool
      big*: BigInt
    of vkBool: b*: bool
    of vkList: items*: seq[Value]
    of vkStr: s*: string
    of vkNone:
      nothing*: bool
      hole*: bool
    of vkGraph:
      edges*: seq[GEdge]
      directed*: bool
    of vkNumSet:
      nsName*: string
      nsMult*: Value
    of vkToken:
      tok*: string
    of vkType:
      typeName*: string
    of vkDist:
      dname*: string
      dparams*: seq[Value]

  RtError* = object of CatchableError


proc fail*(msg: string) {.noreturn.} =
  raise newException(RtError, msg)

type OutputError* = object of RtError

proc failOutput*(msg: string) {.noreturn.} =
  raise newException(OutputError, msg)

type PastEndError* = object of OutputError

proc failUnreached*(msg: string) {.noreturn.} =
  failOutput(msg & " A written position past the end is an error wherever it is, in a brace or " &
             "bold parentheses too; a placeholder set to it, \\small{idx2} = 5, is used only where the list reaches " &
                 "it.")

proc failPastEnd*(msg: string) {.noreturn.} =
  raise newException(PastEndError, msg)

type KindError* = object of RtError

proc failKind*(msg: string) {.noreturn.} =
  raise newException(KindError, msg)

proc newFloat*(x: float64): Value = Value(kind: vkFloat, f: x)
proc newInt*(x: int64): Value = Value(kind: vkInt, i: x)
proc newBool*(x: bool): Value = Value(kind: vkBool, b: x)
proc unflag*(v: Value): Value =
  if v.isNil or not v.single: return v
  new(result)
  result[] = v[]
  result.single = false


proc isList*(v: Value): bool = v != nil and v.kind == vkList and not v.isTemplate

proc asSingle*(v: Value): Value =
  if v.isNil or v.single or v.isList: return v
  new(result)
  result[] = v[]
  result.single = true

proc newList*(xs: sink seq[Value]): Value =
  var xs = xs
  for k in 0 ..< xs.len:
    if xs[k] != nil and xs[k].single: xs[k] = unflag(xs[k])
  Value(kind: vkList, items: xs)

proc newMatrix*(rows: seq[seq[Value]]): Value =
  var rs = newSeqOfCap[Value](rows.len)
  for r in rows: rs.add newList(r)
  result = newList(rs)
  result.isMatrix = true

proc isMat*(v: Value): bool = v != nil and v.kind == vkList and v.isMatrix

proc matColCount*(v: Value): int =
  if v.items.len > 0 and v.items[0].kind == vkList: v.items[0].items.len else: 0

proc listView*(v: Value): Value =
  if v != nil and v.single: newList(@[v]) else: v
proc newStr*(x: sink string): Value = Value(kind: vkStr, s: x)
proc newNone*(): Value = Value(kind: vkNone)
proc newHole*(): Value = Value(kind: vkNone, hole: true)
proc newNothing*(): Value = Value(kind: vkNone, nothing: true)
proc isNothing*(v: Value): bool {.inline.} = v != nil and v.kind == vkNone and v.nothing
proc newToken*(name: string): Value = Value(kind: vkToken, tok: name)
proc newType*(name: string): Value = Value(kind: vkType, typeName: name)

const anyText* = "\\bullet"
const tokenRole* = "\\textcircled{t}"
proc typeText*(name: string): string =
  if name.startsWith("\\"): name else: "\\textsf{" & name & "}"

proc oldKindName*(v: Value): string =
  return case v.kind
         of vkFloat: "an f64"
         of vkInt: "an int"
         of vkBool: "a truth value"
         of vkList: (if v.isTemplate: "a template" elif v.isMatrix: "a matrix" else: "a list")
         of vkStr: "a string"
         of vkNone: "none"
         of vkGraph: "a graph"
         of vkNumSet: "a number set"
         of vkToken: "a token"
         of vkType: (if v.typeName.startsWith("\\l_{"): "a character count that is not known here" else: "a type")
         of vkDist: "a distribution"

const chainOps* = ["<", ">", "\\leq", "\\geq", "\\le", "\\ge", "=", "\\neq",
                   "\\subset", "\\subseteq", "\\supset", "\\supseteq"]

proc convertError(v: Value; own: string) {.noreturn.} =
  let msg = "Cannot use " & v.oldKindName & " as " & own
  if v.kind == vkNone: fail(msg) else: failKind(msg)

proc isNumeric*(v: Value): bool = v.kind in {vkFloat, vkInt}

proc truncToInt64*(x: float64): int64 =
  if x != x or x >= 9223372036854775808.0 or x < -9223372036854775808.0:
    return int64.low
  int64(x)

proc toFloat*(v: Value): float64 =
  case v.kind
  of vkFloat: v.f
  of vkInt: (if v.isBig: toFloat(v.big) else: float64(v.i))
  else: convertError(v, "a number")

proc toInt*(v: Value): int64 =
  case v.kind
  of vkInt: (if v.isBig: (if v.big.isNeg: int64.low else: int64.high) else: v.i)
  of vkFloat: truncToInt64(v.f)
  else: convertError(v, "an int")

proc toBool*(v: Value): bool =
  case v.kind
  of vkBool: v.b
  else: convertError(v, "a truth value")

proc fmtFloat*(x: float64): string =
  if x == x and abs(x) < 1e15 and x == trunc(x):
    return $int64(x) & ".0"
  $x

proc plainFloat*(x: float64): string =
  if x != x: return "nan"
  if x == Inf: return "inf"
  if x == NegInf: return "-inf"
  let r = $x
  var neg = false
  var body = r
  if body.len > 0 and body[0] == '-':
    neg = true
    body = body[1 .. ^1]
  var mant = body
  var ex = 0
  let ePos = body.find({'e', 'E'})
  if ePos >= 0:
    mant = body[0 ..< ePos]
    ex = parseInt(body[ePos + 1 .. ^1])
  var digits = ""
  var point = -1
  for c in mant:
    if c == '.': point = digits.len
    else: digits.add c
  if point < 0: point = digits.len
  point += ex
  var intPart, frac: string
  if point <= 0:
    intPart = "0"
    frac = repeat('0', -point) & digits
  elif point >= digits.len:
    intPart = digits & repeat('0', point - digits.len)
    frac = ""
  else:
    intPart = digits[0 ..< point]
    frac = digits[point .. ^1]
  var k = 0
  while k < intPart.len - 1 and intPart[k] == '0': inc k
  intPart = intPart[k .. ^1]
  var cut = frac.len
  while cut > 0 and frac[cut - 1] == '0': dec cut
  frac = frac[0 ..< cut]
  result = (if neg: "-" else: "") & intPart & "." & (if frac.len > 0: frac else: "0")

proc graphText*(v: Value): string

proc `$`*(v: Value): string =
  if v.isNil: return "nil"
  case v.kind
  of vkFloat: fmtFloat(v.f)
  of vkInt: (if v.isBig: $v.big else: $v.i)
  of vkBool: (if v.b: "true" else: "false")
  of vkList:
    if v.templateName.len > 0: return v.templateName
    var parts = newSeqOfCap[string](v.items.len)
    for it in v.items: parts.add($it)
    "[" & parts.join(", ") & "]"
  of vkStr:
    "\"" & v.s.replace("\"", "\"\"") & "\""
  of vkNone: "none"
  of vkGraph: graphText(v)
  of vkNumSet:
    if v.nsName == "I": "{_identity: true}"
    else: (if v.nsMult.kind == vkInt and not v.nsMult.isBig and v.nsMult.i == 1: "" else: $v.nsMult) & "\\mathbb{" & v.nsName & "}"
  of vkToken: v.tok
  of vkType: typeText(v.typeName)
  of vkDist:
    var parts: seq[string]
    for p in v.dparams: parts.add $p
    v.dname & "(" & parts.join(", ") & ")"

const noNameTemplate* = "NoNameTemplate"

const concatJoins* = "\\operatorname{concat} joins texts and numbers"

proc shownTemplate*(v: Value): string =
  if v.templateName == noNameTemplate: "\\textrm{..}" else: v.templateName

proc templateIn*(v: Value): Value =
  if v.isNil or v.kind != vkList: return nil
  if v.isTemplate: return v
  for it in v.items:
    result = it.templateIn
    if result != nil: return

proc wholeText*(v: Value): Value =
  if v.kind != vkList or not v.isTemplate: return v
  var s = ""
  for it in v.items:
    if it.kind != vkStr: return v
    s.add it.s
  newStr(s)

proc templateAsText*(what, name: string): string =
  what & ", and " & name & " is a template, not a text: its text is \\operatorname{translate}(ROW, " & name &
    "), where ROW has a value for each of its tokens, or is \\emptyset when it has none."

const nodeIdSep* = '\x1d'

proc nodeText(v: Value): string =
  case v.kind
  of vkStr: v.s
  of vkFloat: (if abs(v.f) < Inf and v.f == trunc(v.f): plainFloat(v.f)[0 .. ^3] else: plainFloat(v.f))
  of vkList:
    if v.templateName.len > 0: return v.templateName
    var parts: seq[string]
    for it in v.items: parts.add (if it.kind == vkStr: $it else: nodeText(it))
    "[" & parts.join(",") & "]"
  else: $v

proc shown*(n: GNode): string =
  nodeText(n.value) & (if n.id.isNil: "" else: "#" & nodeText(n.id))

proc isOne(w: Value): bool =
  case w.kind
  of vkInt: not w.isBig and w.i == 1
  of vkFloat: w.f == 1.0
  else: false

const notConnected* = "\\nrightarrow"

proc graphText*(v: Value): string =
  var parts: seq[string]
  for e in v.edges:
    let (src, tgt) = (e.srcNode.shown, e.tgtNode.shown)
    let both = e.relOp == "\\leftrightarrow" or (e.relOp.len == 0 and not v.directed)
    if e.relOp == notConnected:
      parts.add src & " -/-> " & tgt
    elif e.weight.isOne:
      parts.add src & (if both: " <-> " else: " -> ") & tgt
    else:
      let w = $e.weight
      parts.add src & (if both: " <-" & w & "-> " else: " --" & w & "-> ") & tgt
  "Graph{" & parts.join(", ") & "}"

proc display*(v: Value): string =
  if v.kind == vkStr: v.s else: $v
