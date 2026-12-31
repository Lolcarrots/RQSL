import std/[sequtils, tables, json, strutils, options, algorithm, math, sets, atomics]
import values, chars, bullet, traits
from num import textValue, sameValue, wholeBound, noUpperBound

type
  Edge = tuple[tok: string, at, upTo: int]
  Match* = tuple[matched: bool, newCursor: int, captures: Captures, edges: seq[Edge]]

proc matchLang*(c: TCtx; input: string; startCursor: int; tmpl: seq[Value]; stop = -1): Match
proc captureToValue*(s: string): Value

var patternDepth {.threadvar.}: int
const maxPatternDepth = 400

const contentClasses = ["Int", "Word", "Float", "f64", "Hex", "Alpha", "Space", "Tab", "Whitespace", "Newline",
                        "Lower", "Upper", "Punct", "Alone",
                        "String", "Graph", "Bool", "Distribution", "List", "System", "Originator"]

proc numberRun*(s: string; pos: int): int =
  var i = pos
  if i < s.len and s[i] == '-': inc i
  let d0 = i
  while i < s.len and s[i] in {'0'..'9'}: inc i
  if i == d0: return 0
  if i + 1 < s.len and s[i] == '.' and s[i + 1] in {'0'..'9'}:
    inc i
    while i < s.len and s[i] in {'0'..'9'}: inc i
  i - pos

proc classHas(cls: string; ch: char): bool =
  case cls
  of "Int": ch in {'0'..'9'}
  of "Word", "Alpha": ch in {'a'..'z', 'A'..'Z'}
  of "Lower": ch in {'a'..'z'}
  of "Upper": ch in {'A'..'Z'}
  of "Punct": ch in punctChars
  of "Alone": ch notin aloneNot
  of "Hex": ch in {'0'..'9', 'a'..'f', 'A'..'F'}
  of "Float", "f64": ch in {'0'..'9', '.', '+', '-', 'e', 'E'}
  of "Tab": ch == '\t'
  of "Whitespace": ch in {' ', '\t', '\r'}
  of "Space": ch == ' '
  of "Newline": ch in {'\r', '\n'}
  else: false

proc mixChars(input: string; s: int; classes: seq[string]): int =
  var e = s
  while e < input.len:
    var any = false
    for cl in classes:
      if classHas(cl, input[e]):
        any = true
        break
    if not any: break
    inc e
  e - s

proc isMix(captured: string; classes: seq[string]): bool =
  mixChars(captured, 0, classes) == captured.len and
    classes.allIt((let cl = it; captured.anyIt(classHas(cl, it)))) and
    (("Float" notin classes and "f64" notin classes) or floatPartsOK(captured))

proc mixClasses(name: string): seq[string] =
  name[4 .. ^1].split(':')

proc typeFull*(captured, name: string): bool =
  if captured.len == 0: return false
  if name == anyText: return true
  if name.startsWith("Mix:"): return isMix(captured, mixClasses(name))
  if name notin contentClasses: return false
  let norm = if name == "f64": "Float" else: name
  captureWithTrait(captured, 0, norm) == captured

proc typeMergeOf(j: JsonNode): tuple[ok: bool, classes: seq[string]] =
  let u = unwrapParensJ(j)
  case jt(u)
  of "StringLiteral":
    if u{"text"}.getBool: return
    var v = u{"value"}.getStr
    if v == "f64": v = "Float"
    if v in contentClasses: return (true, @[v])
  of "LogicOp":
    if jop(u) != "\\merge": return
    let l = typeMergeOf(u{"left"})
    let r = typeMergeOf(u{"right"})
    if not (l.ok and r.ok): return
    result.ok = true
    for x in l.classes & r.classes:
      if x notin result.classes: result.classes.add x
  else: discard

proc numberHolds(c: TCtx; captured: string; v: Value): bool =
  if captured.len == 0 or numberRun(captured, 0) != captured.len: return false
  let x = captureToValue(captured)
  if v.kind == vkNumSet: c.memberVal(x, v) else: sameValue(x, v)

proc numberEnds(c: TCtx; input: string; s: int; v: Value): seq[int] =
  for e in s + 1 .. s + numberRun(input, s):
    if numberHolds(c, input[s ..< e], v): result.add e

proc patternItems(c: TCtx; v: Value; into: var seq[Value]): bool =
  case v.kind
  of vkStr, vkToken, vkType, vkNumSet, vkInt, vkFloat:
    into.add v
    true
  of vkNone: true
  of vkList:
    if v.isMerge:
      into.add v
      return true
    if not v.isTemplate: return false
    for it in v.items:
      if not patternItems(c, it, into): return false
    true
  else: false

proc sideOf(parts: seq[Value]): Value =
  if parts.len == 1: return parts[0]
  result = newList(parts)
  result.isTemplate = true

proc mergeOf(x, y: seq[Value]): Value =
  result = newList(@[sideOf(x), sideOf(y)])
  result.isMerge = true

proc altsOf(c: TCtx; elems: seq[Value]): seq[seq[Value]] =
  for e in elems:
    var items: seq[Value]
    if patternItems(c, e, items): result.add items

proc valuesOf(c: TCtx; j: JsonNode): seq[Value] =
  let v = c.evalJ(j)
  if jt(j) == "SomeOf": v.items else: @[v]

proc bigOpOf*(j: JsonNode): tuple[ok: bool, op: string, big, body: JsonNode] =
  let u = unwrapParensJ(j)
  if jt(u) != "BinOp" or jop(u) notin ["*", "\\cdot"]: return
  let l = unwrapParensJ(u{"left"})
  if jt(l) != "BigOp": return
  let op = l{"op"}.getStr
  if op notin ["\\bigvee", "\\bigoplus", "\\bigwedge"]: return
  (true, op, l, u{"right"})

proc bigOpValues(c: TCtx; big, body: JsonNode): seq[seq[Value]] =
  let op = big{"op"}.getStr
  let varName = extractJsonName(unwrapParensJ(big{"index_var"}))
  if varName.len == 0: fail(op & "'s variable is a name, as in " & op & "_{i=1}^{3}.")
  let highJ = big{"upper"}
  if highJ.isNil or highJ.kind == JNull: noUpperBound(op)
  let low = wholeBound(c.evalJ(big{"lower"}), op)
  let high = wholeBound(c.evalJ(highJ), op)
  var i = low
  while i <= high:
    let v = c.evalBound(body, varName, newInt(i))
    result.add (if jt(unwrapParensJ(body)) == "SomeOf": v.items else: @[v])
    inc i

type Pat = object
  ok: bool
  alts: seq[seq[Value]]
  exact: bool

proc namesToken(te: TraitEnv; j: JsonNode): bool =
  var toks: seq[string]
  tokensIn(te, j, toks)
  toks.len > 0

proc valuePat(c: TCtx; j: JsonNode): Pat =
  result = Pat(ok: true, exact: true)
  var items: seq[Value]
  if patternItems(c, c.evalJ(j), items): result.alts.add items

const besideWord = "BesideWord"

const wsChars = {' ', '\t', '\n', '\r', '\v', '\f'}

proc wordSides(input: string; s, e: int): bool =
  (s == 0 or input[s - 1] in wsChars) and (e >= input.len or input[e] in wsChars)

proc isWordish(spec: string): bool =
  spec in ["Word", "Alone"] or
    (spec.startsWith("Mix:") and ("Word" in mixClasses(spec) or "Alone" in mixClasses(spec)))

proc saysWord(c: TCtx; j: JsonNode): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "StringLiteral": not u{"text"}.getBool and isWordish(u{"value"}.getStr)
  of "LogicOp":
    let (l, r) = (saysWord(c, u{"left"}), saysWord(c, u{"right"}))
    if jop(u) in ["\\land", "\\merge"]: l or r else: l and r
  of "Symbol", "StyledVar":
    let groups = contentGroups(c.te, extractJsonName(u))
    groups.anyIt(it.allIt(isWordish(it)))
  else: false

proc anyIn(alts: seq[seq[Value]]): bool =
  alts.anyIt(it.anyIt(it.kind == vkType and it.typeName == anyText))

proc patternOf(c: TCtx; j: JsonNode): Pat =
  if j.isNil or j.kind != JObject or isMark(j): return
  case jt(j)
  of "Parens": return patternOf(c, j{"expr"})
  of "LogicOp":
    let op = jop(j)
    case op
    of "\\lor", "\\oplus":
      let l = patternOf(c, j{"left"})
      let r = patternOf(c, j{"right"})
      if not (l.ok and r.ok): return
      return Pat(ok: true, alts: l.alts & r.alts, exact: op == "\\lor" and l.exact and r.exact)
    of "\\land":
      for side in [patternOf(c, j{"left"}), patternOf(c, j{"right"})]:
        if not side.ok or result.ok and anyIn(side.alts): continue
        result.alts = if result.ok and not anyIn(result.alts): result.alts & side.alts else: side.alts
        result.ok = true
      if saysWord(c, j):
        for alt in result.alts.mitems: alt.add newType(besideWord)
      return
    of "\\merge":
      let tm = typeMergeOf(j)
      if tm.ok: return Pat(ok: true, alts: @[@[newType("Mix:" & tm.classes.join(":"))]], exact: true)
      let l = patternOf(c, j{"left"})
      let r = patternOf(c, j{"right"})
      if not (l.ok and r.ok): return
      var alts: seq[seq[Value]]
      for x in l.alts:
        for y in r.alts: alts.add @[mergeOf(x, y)]
      return Pat(ok: true, alts: alts, exact: l.exact and r.exact)
    else: return
  of valueKinds:
    return valuePat(c, j)
  of "Set", "Tuple":
    return (if isTemplateJ(j): valuePat(c, j) else: Pat(ok: true, exact: true))
  of "StringLiteral":
    let v = j{"value"}.getStr
    if j{"text"}.getBool: return Pat(ok: true, alts: @[@[newStr(v)]], exact: true)
    return Pat(ok: true, alts: @[@[newType(v)]], exact: true)
  of "Symbol", "StyledVar":
    let nm = extractJsonName(j)
    if emptyName(nm): return Pat(ok: true, alts: @[newSeq[Value]()], exact: true)
    return valuePat(c, j)
  of "SomeOf", accessKinds:
    return Pat(ok: true, alts: altsOf(c, valuesOf(c, j)), exact: true)
  of "BinOp":
    let b = bigOpOf(j)
    if not b.ok: return (if namesToken(c.te, j): Pat() else: valuePat(c, j))
    return Pat(ok: true, alts: altsOf(c, concat(bigOpValues(c, b.big, b.body))), exact: b.op == "\\bigvee")
  else: return

proc tokenPattern(c: TCtx; name: string): tuple[ok: bool, alts: seq[seq[Value]], trait: Trait, exact: bool] =
  let t = c.te.lookupTraits(name)
  if t.isNone: return
  for item in t.get:
    if item.kind == trMember and not item.neg:
      let p = patternOf(c, item.mj)
      if p.ok: return (not anyIn(p.alts), p.alts, item, p.exact)

proc mayHavePattern(c: TCtx; name: string): bool =
  let t = c.te.lookupTraits(name)
  if t.isNone: return false
  for item in t.get:
    if item.kind == trMember and not item.neg: return true
  false

proc fullMatch(c: TCtx; captured: string; alts: seq[seq[Value]]): bool =
  for alt in alts:
    let r = matchLang(c, captured, 0, alt)
    if r.matched and r.newCursor == captured.len: return true
  false

proc validateCapture*(c: TCtx; captured, name: string; skip: Trait = nil): bool

proc fits(c: TCtx; captured, name: string; skip: Trait = nil): bool
proc definedTok*(c: TCtx; name: string): bool
proc permissiveTok*(c: TCtx; name: string): bool

var wholeOnly* {.threadvar.}: bool
var aboutTok {.threadvar.}: string
var isNumber {.threadvar.}: bool
var inNumber {.threadvar.}: bool

type Place = tuple[text: ptr string, at: int]

var place {.threadvar.}: Place

template inPlace(p: Place; body: untyped): untyped =
  let was = place
  place = p
  try: body
  finally: place = was

template further(k: int; body: untyped): untyped =
  inPlace((place.text, place.at + k), body)

proc fitsAt(c: TCtx; input: string; s, e: int; name: string; skip: Trait = nil): bool =
  inPlace((unsafeAddr input, s), validateCapture(c, input[s ..< e], name, skip))

proc valueHolds(c: TCtx; captured: string; v: Value): bool =
  case v.kind
  of vkToken: validateCapture(c, captured, v.tok)
  of vkStr: captured == v.s
  of vkType: typeFull(captured, v.typeName)
  of vkInt, vkFloat, vkNumSet: not inNumber and numberHolds(c, captured, v)
  of vkNone: captured.len == 0
  of vkList:
    var items: seq[Value]
    if not patternItems(c, v, items): return false
    fullMatch(c, captured, @[items])
  else: false

var curRes {.threadvar.}: ptr Captures
var curToks {.threadvar.}: HashSet[string]
var curLens {.threadvar.}: ptr Captures
var openHolds {.threadvar.}: bool
var openCount {.threadvar.}: int
var lensPending {.threadvar.}: bool
var lensFinal {.threadvar.}: bool

template negated(body: untyped): bool =
  let side = openHolds
  openHolds = not side
  try: not body
  finally: openHolds = side

proc sameMatchToken(j: JsonNode): bool =
  jt(j) in ["Symbol", "StyledVar"] and extractJsonName(j) in curToks

type OneTrait = tuple[row: JsonNode, te: TraitEnv]

proc traitsOf(c: TCtx; j: JsonNode): tuple[tok: string, each: seq[OneTrait]] =
  let tok = extractJsonName(j)
  if jt(j) notin ["Symbol", "StyledVar"] or not isTokenName(c.te, tok):
    fail("\\Finv takes a token, as \\Finv(\\mathrm{a}): what fits nothing that is said of that token.")
  var root = c.te
  while root.parent != nil: root = root.parent
  let rows = if root.descs.isNil: @[] else: root.descs.getOrDefault(tok, @[])
  if rows.len == 0:
    fail("\\Finv(" & tok & ") is what fits nothing that is said of " & tok & ", and no description says anything of " &
        "" & tok & ".")
  result.tok = tok
  for w in rows:
    let one = TraitEnv(parent: root)
    processDescribe(one, %*{"_type": "DescribeStmt", "name": tok, "trait": w}, c.evalJ)
    one.traits = {tok: one.traits.getOrDefault(tok)}.toTable
    result.each.add (w, one)

proc fitsTrait(c: TCtx; captured, tok: string; one: OneTrait): bool =
  let savedRes = curRes
  curRes = nil
  defer: curRes = savedRes
  var c1 = c
  c1.te = one.te
  fits(c1, captured, tok)

proc fitsSomeTrait(c: TCtx; captured: string; j: JsonNode): bool =
  if jt(unwrapParensJ(j)) == "Bullet": return true
  let ts = traitsOf(c, j)
  for one in ts.each:
    if fitsTrait(c, captured, ts.tok, one): return true
  false

proc captureIn(c: TCtx; captured: string; j: JsonNode): bool
proc countHolds(c: TCtx; captured: string; t: Trait): bool
proc countBoundsHold(c: TCtx; t: Trait; k: int): bool

proc anyPiece(c: TCtx; captured: string; j: JsonNode): bool =
  let u = unwrapParensJ(j)
  if jt(u) == "Not": return negated(captureIn(c, captured, u{"expr"}))
  if jt(u) == "LogicOp" and jop(u) == "\\lor":
    return anyPiece(c, captured, u{"left"}) or anyPiece(c, captured, u{"right"})
  if isMark(u): return markHolds(u)
  if jt(u) == "Bullet": return permissiveTok(c, aboutTok)
  if wholeOnly: return captureIn(c, captured, u)
  if jt(u) == "StringLiteral":
    let v = u{"value"}.getStr
    if u{"text"}.getBool:
      return (if v.len == 0: captured.len == 0 else: captured.contains(v))
    let cls = case v
              of "Int": {'0'..'9'}
              of "Word", "Alpha": {'a'..'z', 'A'..'Z'}
              of "Lower": {'a'..'z'}
              of "Upper": {'A'..'Z'}
              of "Punct": punctChars
              of "Alone": {'\0'..'\255'} - aloneNot
              of "Hex": {'0'..'9', 'a'..'f', 'A'..'F'}
              of "Space": {' '}
              of "Tab": {'\t'}
              of "Whitespace": {' ', '\t', '\r'}
              of "Newline": {'\n', '\r'}
              else: {}
    if cls != {}:
      for ch in captured:
        if ch in cls: return true
      return false
    case v
    of "Float", "f64":
      for i in 0 .. captured.len - 3:
        if captured[i] in {'0'..'9'} and captured[i + 1] == '.' and captured[i + 2] in {'0'..'9'}:
          return true
      return false
    of "String": return captured.len > 0
    of "Graph", "Bool", "Distribution", "List", "System", "Originator": return false
    else: discard
  if captureIn(c, captured, u): return true
  let wasIn = inNumber
  inNumber = wasIn or isNumber
  defer: inNumber = wasIn
  let ends = charStarts(captured)
  for i in 0 ..< ends.high:
    for k in i + 1 .. ends.high:
      if k - i == ends.high: continue
      if further(ends[i], captureIn(c, captured[ends[i] ..< ends[k]], u)): return true
  false

proc captureIn(c: TCtx; captured: string; j: JsonNode): bool =
  if j.isNil or j.kind != JObject: return false
  if isMark(j): return markHolds(j)
  case jt(j)
  of "Parens": captureIn(c, captured, j{"expr"})
  of "LogicOp":
    case jop(j)
    of "\\land": captureIn(c, captured, j{"left"}) and captureIn(c, captured, j{"right"})
    of "\\lor": captureIn(c, captured, j{"left"}) or captureIn(c, captured, j{"right"})
    of "\\oplus":
      let before = openCount
      let l = captureIn(c, captured, j{"left"})
      let r = captureIn(c, captured, j{"right"})
      if openCount == before: return l != r
      let nl = negated(captureIn(c, captured, j{"left"}))
      let nr = negated(captureIn(c, captured, j{"right"}))
      if openHolds: (l or r) and (nl or nr)
      else: (l and nr) or (r and nl)
    of "\\merge":
      let tm = typeMergeOf(j)
      if tm.ok: return typeFull(captured, "Mix:" & tm.classes.join(":"))
      for k in charStarts(captured):
        let a = captured[0 ..< k]
        let b = captured[k .. ^1]
        if (captureIn(c, a, j{"left"}) and further(k, captureIn(c, b, j{"right"}))) or
           (captureIn(c, a, j{"right"}) and further(k, captureIn(c, b, j{"left"}))):
          return true
      false
    else: c.evalIn(captured, j)
  of "Set", "Tuple": isTemplateJ(j) and valueHolds(c, captured, c.evalJ(j))
  of "Bullet": captured.len > 0
  of valueKinds: valueHolds(c, captured, c.evalJ(j))
  of "Not": negated(anyPiece(c, captured, j{"expr"}))
  of "Finv": negated(fitsSomeTrait(c, captured, j{"expr"}))
  of "SomeOf", accessKinds: valuesOf(c, j).anyIt(valueHolds(c, captured, it))
  of "StringLiteral":
    let v = j{"value"}.getStr
    if j{"text"}.getBool: captured == v
    elif v in positionTypes: captured.len == 0
    else: typeFull(captured, v)
  of "Symbol", "StyledVar":
    let nm = extractJsonName(j)
    if emptyName(nm): return captured.len == 0
    if j{"style"}.getStr == "mathbb": return c.evalIn(captured, j)
    valueHolds(c, captured, c.evalJ(j))
  of "BinOp":
    let b = bigOpOf(j)
    if not b.ok: return (if namesToken(c.te, j): c.evalIn(captured, j) else: valueHolds(c, captured, c.evalJ(j)))
    var n = 0
    let vals = bigOpValues(c, b.big, b.body)
    for v in vals:
      if v.anyIt(valueHolds(c, captured, it)): inc n
    case b.op
    of "\\bigvee": n >= 1
    of "\\bigoplus": n mod 2 == 1
    else: n == vals.len
  of "RelOp":
    var e = c.te
    while e != nil:
      let t = e.counts.getOrDefault(cast[pointer](j))
      if t != nil:
        case t.kind
        of trCharCount: return countBoundsHold(c, t, charCount(captured))
        of trCount: return countHolds(c, captured, t)
        of trNotRead: fail(t.why)
        else:
          inc openCount
          return openHolds
      e = e.parent
    c.evalIn(captured, j)
  else: c.evalIn(captured, j)

proc boundsHold(bounds: seq[tuple[op: string, n: float64]]; k: int): bool =
  let x = float64(k)
  for b in bounds:
    let ok = case b.op
             of "<": x < b.n
             of ">": x > b.n
             of "\\leq", "\\le": x <= b.n
             of "\\geq", "\\ge": x >= b.n
             of "=": x == b.n
             of "\\neq": x != b.n
             else: false
    if not ok: return false
  true

proc spotsOf(c: TCtx; captured, name: string): seq[int] =
  for item in c.te.lookupTraits(name).get(@[]):
    if item.kind != trMember or item.neg or jt(unwrapParensJ(item.mj)) != "SomeOf": continue
    for i, e in valuesOf(c, unwrapParensJ(item.mj)):
      if valueHolds(c, captured, e): result.add i
    return

proc typedCapture*(te: TraitEnv; captured, name: string): Value

var relCacheTe {.threadvar.}: TraitEnv
var relCacheGen {.threadvar.}: int
var relCache {.threadvar.}: seq[Trait]

proc allRelations(te: TraitEnv): seq[Trait] =
  if relCacheTe == te and relCacheGen == relGen.load and te != nil: return relCache
  var out0: seq[Trait]
  var e = te
  while e != nil:
    for name, ts in e.traits:
      for t in ts:
        if t.kind == trRelation and t notin out0: out0.add t
    e = e.parent
  relCacheTe = te
  relCacheGen = relGen.load
  relCache = out0
  out0

var matchDepth {.threadvar.}: int
var assumed {.threadvar.}: seq[(string, Value)]
var deriving {.threadvar.}: seq[string]

proc relValue*(c: TCtx; tok: string; v: Value): Value

proc assumedOf(name: string): Value =
  for i in countdown(assumed.high, 0):
    if assumed[i][0] == name: return assumed[i][1]
  nil

proc pinnedValue*(c: TCtx; name: string): tuple[has: bool, v: Value] =
  let av = assumedOf(name)
  if av != nil: return (true, av)
  let t = c.te.lookupTraits(name)
  if t.isNone: return (false, nil)
  if name in deriving: return (false, nil)
  let savedDepth = matchDepth
  matchDepth = 0
  defer: matchDepth = savedDepth
  var cands: seq[Value]
  deriving.add name
  for item in t.get:
    case item.kind
    of trLiteral: cands.add newStr(item.lit)
    of trMember:
      if not item.neg:
        var v: Value = nil
        try: v = c.evalJ(item.mj)
        except RtError: v = nil
        if v != nil:
          let u = wholeText(unflag(v))
          if u.kind in {vkInt, vkFloat, vkStr}: cands.add u
    of trCompare:
      if jop(item.j) == "=": cands.add c.evalJ(item.j{"right"})
    else: discard
  for r in allRelations(c.te):
    let j = r.relJ
    if jt(j) != "RelOp" or jop(j) != "=": continue
    var other: JsonNode = nil
    if extractJsonName(j{"left"}) == name and jt(j{"left"}) in ["Symbol", "StyledVar"]: other = j{"right"}
    elif extractJsonName(j{"right"}) == name and jt(j{"right"}) in ["Symbol", "StyledVar"]: other = j{"left"}
    if other.isNil: continue
    var binds: seq[(string, Value)]
    var ok = true
    for tok in r.relToks:
      if tok == name: continue
      let q = pinnedValue(c, tok)
      if not q.has or q.v.isNil:
        ok = false
        break
      binds.add (tok, relValue(c, tok, q.v))
    if not ok: continue
    try:
      let v = unflag(c.evalBinds(other, binds))
      if v != nil and v.kind in {vkInt, vkFloat, vkStr}: cands.add v
    except RtError: discard
  discard deriving.pop
  if cands.len == 0: return (false, nil)
  for v in cands:
    if not sameValue(relValue(c, name, v), relValue(c, name, cands[0])): return (true, nil)
  let text = textOf(cands[0])
  let tv = typedCapture(c.te, text, name)
  assumed.add (name, tv)
  defer: discard assumed.pop
  if not fitsAt(c, text, 0, text.len, name): return (true, nil)
  (true, tv)

proc relValue*(c: TCtx; tok: string; v: Value): Value =
  if v.isNil or v.kind != vkStr or tok.startsWith(lenPrefix): return v
  if getContentTraits(c.te, tok).len > 0: return v
  captureToValue(v.s)

var fixing {.threadvar.}: seq[string]

proc fixedCharCount*(c: TCtx; tok: string): int

proc possibleTexts*(c: TCtx; tok: string): tuple[told: bool, texts: seq[string]] =
  let t = c.te.lookupTraits(tok)
  if t.isNone: return
  var sets: seq[seq[string]]
  var groups: Table[int, tuple[texts: seq[string], others: bool]]
  for item in t.get:
    case item.kind
    of trLiteral: sets.add @[item.lit]
    of trMember:
      if item.neg: continue
      let p = patternOf(c, item.mj)
      if p.ok and p.exact and p.alts.len > 0 and p.alts.allIt(it.allIt(it.kind == vkStr)):
        sets.add p.alts.mapIt(it.mapIt(it.s).join)
    of trStr:
      let s = item.s
      if s.startsWith("Lit:"): groups.mgetOrPut(item.grp, (@[], false)).texts.add s[4 .. ^1]
      else: groups.mgetOrPut(item.grp, (@[], false)).others = true
    else: discard
  for g in groups.values:
    if g.texts.len > 0 and not g.others: sets.add g.texts
  if sets.len == 0: return
  result.told = true
  for x in sets[0]:
    var inAll = x notin result.texts
    for k in 1 ..< sets.len:
      if x notin sets[k]: inAll = false
    if inAll and validateCapture(c, x, tok): result.texts.add x

proc narrow(lo, hi: var int; bounds: seq[tuple[op: string, n: float64]]) =
  for b in bounds:
    case b.op
    of "<": hi = min(hi, int(ceil(b.n)) - 1)
    of "\\leq", "\\le": hi = min(hi, int(floor(b.n)))
    of ">": lo = max(lo, int(floor(b.n)) + 1)
    of "\\geq", "\\ge": lo = max(lo, int(ceil(b.n)))
    of "=":
      lo = max(lo, int(ceil(b.n)))
      hi = min(hi, int(floor(b.n)))
    else: discard

proc firstHeld*(bounds: seq[tuple[op: string, n: float64]]; lo, hi: int): int =
  var (a, b) = (lo, hi)
  narrow(a, b, bounds)
  while a <= b:
    if boundsHold(bounds, a): return a
    if a == b: break
    inc a
  -1

proc countRange*(c: TCtx; tok: string): tuple[lo, hi: int] =
  result = (1, high(int))
  let t = c.te.lookupTraits(tok)
  if t.isNone or tok in fixing: return
  fixing.add tok
  defer: discard fixing.pop
  if validateCapture(c, "", tok): result.lo = 0
  proc told(item: Trait): seq[tuple[op: string, n: float64]] =
    result = item.cbounds
    for b in item.lbounds:
      var binds: seq[(string, Value)]
      for x in b.toks:
        let k = if x.startsWith(lenPrefix): fixedCharCount(c, x[lenPrefix.len .. ^1]) else: -1
        if k >= 0: binds.add (x, newInt(k))
      if binds.len < b.toks.len: continue
      let v = c.evalBinds(b.j, binds)
      if v.isNumeric: result.add (b.op, toFloat(v))
  for item in t.get:
    if item.kind == trCharCount: narrow(result.lo, result.hi, told(item))
    elif item.kind == trMember and item.neg:
      var e = c.te
      while e != nil:
        let k = e.counts.getOrDefault(cast[pointer](unwrapParensJ(item.mj)))
        if k != nil and k.kind == trCharCount and
           (k.lbounds.len == 0 or told(k).len == k.cbounds.len + k.lbounds.len):
          let first = firstHeld(told(k), 1, high(int))
          if first >= 0: result.hi = min(result.hi, first - 1)
        e = e.parent

proc fixedCharCount*(c: TCtx; tok: string): int =
  let p = possibleTexts(c, tok)
  if p.told:
    var lens: HashSet[int]
    for x in p.texts: lens.incl charCount(x)
    if lens.len == 1:
      for k in lens: return k
    return -1
  let r = countRange(c, tok)
  if r.lo == r.hi: r.lo else: -1

proc countBoundsHold(c: TCtx; t: Trait; k: int): bool =
  if not boundsHold(t.cbounds, k): return false
  var unknown = false
  var pending = false
  for b in t.lbounds:
    var binds: seq[(string, Value)]
    for x in b.toks:
      let isLen = x.startsWith(lenPrefix)
      let tok = if isLen: x[lenPrefix.len .. ^1] else: x
      if curLens != nil and curLens[].hasKey(x): binds.add (x, relValue(c, x, curLens[][x]))
      elif tok in curToks and not lensFinal: pending = true
      else:
        let f = if isLen: fixedCharCount(c, tok) else: -1
        if f >= 0: binds.add (x, newInt(f))
        else: unknown = true
    if binds.len < b.toks.len: continue
    let v = c.evalBinds(b.j, binds)
    if not v.isNumeric: unknown = true
    elif not boundsHold(@[(b.op, toFloat(v))], k): return false
  if unknown or pending: inc openCount
  if pending: lensPending = true
  (not unknown or openHolds) and (not pending or not openHolds)

proc asStatement*(v: Value): Value =
  if v.isList and v.items.allIt(it.kind == vkBool): newBool(v.items.allIt(it.b)) else: v

proc relHolds(c: TCtx; r: Trait; binds: seq[(string, Value)]; final: bool): bool =
  var all: seq[(string, Value)]
  for b in binds: all.add (b[0], relValue(c, b[0], b[1]))
  if not final:
    for tok in r.relMay:
      if tok in curToks and not all.anyIt(it[0] == tok): return true
  for tok in r.relToks:
    var have = false
    for b in binds:
      if b[0] == tok: have = true
    if have: continue
    if tok.startsWith(lenPrefix):
      if final: continue
      return true
    if tok in deriving: return true
    let n0 = assumed.len
    for b in all: assumed.add b
    let p = pinnedValue(c, tok)
    assumed.setLen(n0)
    if not p.has: return not final
    if p.v.isNil: return false
    all.add (tok, relValue(c, tok, p.v))
  try:
    let v = inPlace((nil, 0), c.evalBinds(r.relJ, all))
    if v.isNil: return false
    let said = asStatement(v)
    said.kind == vkBool and said.b
  except RtError:
    false

proc capturedMembersHold(c: TCtx; captured, name: string): bool =
  if curRes == nil or name notin curToks: return true
  var e = c.te
  while e != nil:
    for owner, ts in e.traits:
      if owner == name or owner notin curToks or not curRes[].hasKey(owner): continue
      let ov = unflag(curRes[][owner])
      let otext = if ov.kind == vkStr: ov.s else: $ov
      for t in ts:
        if t.kind == trMember and not t.neg and jt(t.mj) in ["Symbol", "StyledVar"] and
           extractJsonName(t.mj) == name and
           not inPlace((nil, 0), valueHolds(c, otext, typedCapture(c.te, captured, name))):
          return false
    e = e.parent
  true

proc relationsHold(c: TCtx; captured, name: string): bool =
  var v: Value = nil
  for r in allRelations(c.te):
    if name notin r.relToks and lenKey(name) notin r.relToks and
       not (name in r.relMay and curRes != nil and r.relToks.anyIt(curRes[].hasKey(it))): continue
    if v.isNil: v = typedCapture(c.te, captured, name)
    var binds = @[(name, v)]
    if lenKey(name) in r.relToks: binds.add (lenKey(name), newStr(captured))
    if curRes != nil:
      for tok in r.relToks & r.relMay:
        if tok != name and curRes[].hasKey(tok): binds.add (tok, curRes[][tok])
    if not relHolds(c, r, binds, final = matchDepth == 0): return false
  true

proc numberToken*(te: TraitEnv; name: string): bool =
  for t in getContentTraits(te, name):
    if t notin ["Int", "Float"]: return false
    result = true

proc anySharing(holds: proc (): bool): bool =
  for s in sharings:
    sharing[aboutMark] = s
    result = holds()
    sharing.del aboutMark
    if result: return

proc itemHolds*(c: TCtx; item: Trait; captured: string; number: bool): bool =
  let was = isNumber
  isNumber = number
  defer: isNumber = was
  let wasAbout = aboutTok
  defer: aboutTok = wasAbout
  if item.kind == trMember: aboutTok = item.about
  if item.kind == trMember and item.marks and aboutMark notin sharing:
    return anySharing(proc (): bool = itemHolds(c, item, captured, number))
  case item.kind
  of trMember:
    if not item.neg and sameMatchToken(item.mj):
      let nm = extractJsonName(item.mj)
      return curRes == nil or not curRes[].hasKey(nm) or valueHolds(c, captured, curRes[][nm])
    if item.neg: negated(anyPiece(c, captured, item.mj))
    else: captureIn(c, captured, item.mj)
  of trCount: countHolds(c, captured, item)
  of trCharCount: countBoundsHold(c, item, charCount(captured))
  else: true

proc lensHold(c: TCtx; captured, name: string; skip: Trait): bool =
  let t = c.te.lookupTraits(name)
  if t.isSome:
    for item in t.get:
      if item != skip and not itemHolds(c, item, captured, numberToken(c.te, name)): return false
  true

proc allRead(te: TraitEnv; name: string) =
  for item in te.lookupTraits(name).get(@[]):
    if item.kind == trNotRead: fail(item.why)

proc fits(c: TCtx; captured, name: string; skip: Trait = nil): bool =
  let te = c.te
  let was = aboutMark
  aboutMark = name
  defer: aboutMark = was
  allRead(te, name)
  if violatesComparisonTrait(te, captured, name): return false
  let t = te.lookupTraits(name)
  if t.isSome:
    for item in t.get:
      if item == skip: continue
      if item.kind == trLiteral and captured != item.lit: return false
      if item.kind in {trMember, trCount, trCharCount} and
         not itemHolds(c, item, captured, item.kind == trMember and item.neg and numberToken(te, name)): return false
      if item.kind == trNever: return false
  if captured.len > 0:
    let groups = contentGroups(te, name)
    for g in groups:
      var anyFull = false
      for tr in g:
        if captureWithTrait(captured, 0, tr) == captured:
          anyFull = true
          break
      if not anyFull: return false
  elif contentGroups(te, name).len > 0: return false
  if not relationsHold(c, captured, name): return false
  capturedMembersHold(c, captured, name)

type May = tuple[may, sure: bool]

proc countOf(c: TCtx; j: JsonNode): Trait =
  var e = c.te
  while e != nil:
    let t = e.counts.getOrDefault(cast[pointer](j))
    if t != nil: return (if t.kind == trCount: t else: nil)
    e = e.parent

proc runHolds(c: TCtx; captured: string; t: Trait): bool

proc readRow(w: JsonNode): tuple[what: JsonNode, neg: bool] =
  if jt(w) != "RelOp": return
  case jop(w)
  of "\\in", "=": (w{"right"}, false)
  of "\\notin", "\\neq": (w{"right"}, true)
  else: (nil, false)

proc mayGrant(c: TCtx; j: JsonNode; neg: bool): May =
  let u = unwrapParensJ(j)
  if isMark(u): return (false, false)
  case jt(u)
  of "Not": mayGrant(c, u{"expr"}, not neg)
  of "LogicOp":
    if neg and jop(u) != "\\lor": return
    let l = mayGrant(c, u{"left"}, neg)
    let r = mayGrant(c, u{"right"}, neg)
    case jop(u)
    of "\\lor", "\\oplus":
      (l.may or r.may, if neg: l.sure or r.sure else: l.sure and r.sure)
    of "\\land": (l.may or r.may, l.sure or r.sure)
    of "\\merge": (l.may and r.may, l.sure and r.sure)
    else: (false, false)
  of "Finv":
    if jt(unwrapParensJ(u{"expr"})) == "Bullet": return (neg, false)
    for one in traitsOf(c, u{"expr"}).each:
      let w = readRow(one.row)
      if w.what != nil and mayGrant(c, w.what, w.neg != not neg).may: return (true, false)
    (false, false)
  of "RelOp": (not neg and countOf(c, u) != nil, false)
  of "Symbol", "StyledVar":
    let nm = extractJsonName(u)
    let ok = not neg and (emptyName(nm) or not isTokenName(c.te, nm) or definedTok(c, nm))
    (ok, ok)
  else: (not neg, not neg)

var inMerge {.threadvar.}: bool

proc besideSpace(captured: string): bool =
  place.text == nil or not place.text[].continuesWith(captured, place.at) or
    wordSides(place.text[], place.at, place.at + captured.len)

proc grants(c: TCtx; captured: string; j: JsonNode; neg: bool): bool =
  let u = unwrapParensJ(j)
  if isMark(u): return false
  template holds(x: JsonNode; no: bool): bool =
    (if no: negated(anyPiece(c, captured, x)) else: captureIn(c, captured, x))
  case jt(u)
  of "Not": grants(c, captured, u{"expr"}, not neg)
  of "LogicOp":
    let (l, r) = (u{"left"}, u{"right"})
    case jop(u)
    of "\\lor":
      if neg: (grants(c, captured, l, true) and holds(r, true)) or
              (grants(c, captured, r, true) and holds(l, true))
      else: grants(c, captured, l, false) or grants(c, captured, r, false)
    of "\\land":
      not neg and ((grants(c, captured, l, false) and holds(r, false)) or
                   (grants(c, captured, r, false) and holds(l, false)))
    of "\\oplus":
      not neg and ((grants(c, captured, l, false) and negated(captureIn(c, captured, r))) or
                   (grants(c, captured, r, false) and negated(captureIn(c, captured, l))))
    of "\\merge":
      if neg: return false
      if typeMergeOf(u).ok: return captureIn(c, captured, u)
      if not inMerge:
        inMerge = true
        defer: inMerge = false
        return grants(c, captured, u, false) and (not saysWord(c, u) or besideSpace(captured))
      for k in charStarts(captured):
        let a = captured[0 ..< k]
        let b = captured[k .. ^1]
        if (grants(c, a, l, false) and further(k, grants(c, b, r, false))) or
           (grants(c, a, r, false) and further(k, grants(c, b, l, false))):
          return true
      false
    else: false
  of "Finv":
    if jt(unwrapParensJ(u{"expr"})) == "Bullet": return neg and captured.len > 0
    let ts = traitsOf(c, u{"expr"})
    if not neg and not captureIn(c, captured, u): return false
    for one in ts.each:
      let w = readRow(one.row)
      if w.what != nil and grants(c, captured, w.what, w.neg != not neg) and
         (not neg or fitsTrait(c, captured, ts.tok, one)): return true
    false
  of "RelOp": not neg and runHolds(c, captured, countOf(c, u))
  else: not neg and captureIn(c, captured, u)

proc pinnedBy(c: TCtx; r: Trait; name: string): bool =
  let j = r.relJ
  if jt(j) != "RelOp": return false
  template isIt(x: JsonNode): bool = jt(x) in ["Symbol", "StyledVar"] and extractJsonName(x) == name
  if jop(j) == "\\in": return isIt(j{"left"}) and jt(j{"right"}) == "StringLiteral"
  if jop(j) != "=" or not (isIt(j{"left"}) or isIt(j{"right"})): return false
  for tok in r.relToks:
    let t = if tok.startsWith(lenPrefix): tok[lenPrefix.len .. ^1] else: tok
    if t != name and not definedTok(c, t): return false
  true

proc granted(c: TCtx; item: Trait): May =
  case item.kind
  of trLiteral: (true, true)
  of trStr:
    let sure = isClass(item.s) or item.s.startsWith("Lit:")
    (sure, sure)
  of trMember: mayGrant(c, item.mj, item.neg)
  of trCount: (true, false)
  of trCompare: (jop(item.j) == "=", jop(item.j) == "=")
  else: (false, false)

var defining {.threadvar.}: seq[string]

proc grantOf(c: TCtx; name: string): Grant =
  if name in defining: return grNever
  defining.add name
  defer: discard defining.pop
  let t = c.te.lookupTraits(name)
  if t.isNone: return grNever
  for item in t.get:
    let g = granted(c, item)
    if g.sure: return grAlways
    if g.may: result = grSometimes
  for r in allRelations(c.te):
    if pinnedBy(c, r, name): return grAlways

proc definedTok*(c: TCtx; name: string): bool = grantOf(c, name) != grNever

proc grantsAnyWay(c: TCtx; captured: string; item: Trait): bool =
  anySharing(proc (): bool = grants(c, captured, item.mj, item.neg))

proc mayBe(c: TCtx; captured, name: string; skip: Trait): bool =
  let was = aboutMark
  aboutMark = name
  defer: aboutMark = was
  let g = grantOf(c, name)
  if g == grNever: return false
  if g == grAlways and captured.len > 0: return true
  let wasAbout = aboutTok
  defer: aboutTok = wasAbout
  for item in c.te.lookupTraits(name).get(@[]):
    if item.kind == trMember: aboutTok = item.about
    let ok = case item.kind
             of trMember:
               if item == skip: true
               elif sameMatchToken(item.mj): not item.neg and definedTok(c, extractJsonName(item.mj))
               elif item.marks and aboutMark notin sharing:
                 grantsAnyWay(c, captured, item)
               else: grants(c, captured, item.mj, item.neg)
             of trLiteral, trCompare: granted(c, item).may
             of trCount: runHolds(c, captured, item)
             else: false
    if ok: return true
  for r in allRelations(c.te):
    if pinnedBy(c, r, name): return true
  false

proc validateCapture*(c: TCtx; captured, name: string; skip: Trait = nil): bool =
  fits(c, captured, name, skip) and mayBe(c, captured, name, skip)

proc takesAll(c: TCtx; j: JsonNode; neg: bool): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "Bullet": true
  of "Finv": neg and jt(unwrapParensJ(u{"expr"})) == "Bullet"
  of "Not": takesAll(c, u{"expr"}, not neg)
  of "LogicOp":
    let l = takesAll(c, u{"left"}, neg)
    let r = takesAll(c, u{"right"}, neg)
    if jop(u) == (if neg: "\\land" else: "\\lor"): l or r
    elif jop(u) in ["\\land", "\\lor"]: l and r
    else: false
  of "Symbol", "StyledVar":
    let nm = extractJsonName(u)
    not neg and isTokenName(c.te, nm) and permissiveTok(c, nm)
  else: false

proc permissiveTok*(c: TCtx; name: string): bool =
  let t = c.te.lookupTraits(name)
  if t.isNone or name in defining or grantOf(c, name) == grNever: return false
  defining.add name
  defer: discard defining.pop
  for item in t.get:
    let all = case item.kind
              of trStr: item.s.startsWith("Unshared")
              of trMember: takesAll(c, item.mj, item.neg)
              else: false
    if not all: return false
  for r in allRelations(c.te):
    if name in r.relToks or lenKey(name) in r.relToks: return false
  true

proc captureToValue*(s: string): Value =
  let x = textValue(s)
  if x != nil: x else: newStr(s)

proc namesNumber(j: JsonNode; text: string): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "LogicOp": namesNumber(u{"left"}, text) or namesNumber(u{"right"}, text)
  of "Number":
    let v = textValue(text)
    v != nil and v.isNumeric and v.toFloat == u{"value"}.getFloat
  else: false

proc takenAsNumber(j: JsonNode; text: string; neg: bool): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "Not": takenAsNumber(u{"expr"}, text, not neg)
  of "LogicOp":
    jop(u) != "\\merge" and (takenAsNumber(u{"left"}, text, neg) or takenAsNumber(u{"right"}, text, neg))
  of "StringLiteral":
    not neg and not u{"text"}.getBool and u{"value"}.getStr in ["Int", "Float", "f64"] and typeFull(text, u{"value"}.getStr)
  else: false

proc typedCapture*(te: TraitEnv; captured, name: string): Value =
  let traits = getContentTraits(te, name)
  if "Int" in traits:
    let x = textValue(captured)
    if x != nil and x.kind == vkInt: return x
  if "Float" in traits:
    if captured.len > 0 and captureWithTrait(captured, 0, "Float") == captured:
      try: return newFloat(parseFloat(captured))
      except ValueError: discard
  for t in te.lookupTraits(name).get(@[]):
    if t.kind == trMember and (t.marks and namesNumber(t.mj, captured) or takenAsNumber(t.mj, captured, t.neg)):
      return textValue(captured)
  return newStr(captured)

proc runsIn(c: TCtx; j: JsonNode; into: var seq[Trait]): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "RelOp":
    let t = countOf(c, u)
    if t != nil: into.add t
    t != nil
  of "LogicOp":
    let l = runsIn(c, u{"left"}, into)
    let r = runsIn(c, u{"right"}, into)
    l and r
  else: false

proc runsOf(c: TCtx; name: string): tuple[runs: seq[Trait], alone, free: bool] =
  result.alone = true
  for item in c.te.lookupTraits(name).get(@[]):
    case item.kind
    of trCount: result.runs.add item
    of trMember:
      if item.neg: continue
      if takesAll(c, item.mj, false): result.free = true
      if not runsIn(c, item.mj, result.runs) and mayGrant(c, item.mj, false).may: result.alone = false
    else:
      if granted(c, item).may: result.alone = false

proc occKey*(name: string; i: int): string =
  name & "\x00" & $i

proc markRows(te: TraitEnv; name: string): seq[JsonNode] =
  for r in allRelations(te):
    if name in r.relToks and holdsMark(r.relJ): result.add r.relJ

proc relGives(j: JsonNode; name: string; neg = false): bool =
  let u = unwrapParensJ(j)
  case jt(u)
  of "Not": relGives(u{"expr"}, name, not neg)
  of "SquareBracket": relGives(u{"content"}, name, neg)
  of "LogicOp": relGives(u{"left"}, name, neg) or relGives(u{"right"}, name, neg)
  of "RelOp":
    jop(u) in ["\\in", "\\notin"] and extractJsonName(u{"left"}) == name and
      markGiven(u{"right"}, neg != (jop(u) == "\\notin"))
  else: false

proc unsharedTok*(te: TraitEnv; name: string): bool =
  "Unshared" in traitStrs(te, name) or
    te.lookupTraits(name).get(@[]).anyIt(it.kind == trMember and it.marks and markGiven(it.mj, it.neg)) or
    markRows(te, name).anyIt(relGives(it, name))

proc choosesSharing(te: TraitEnv; name: string): bool =
  te.lookupTraits(name).get(@[]).anyIt(it.kind == trMember and it.marks) or markRows(te, name).len > 0
proc occRule*(te: TraitEnv; name: string): tuple[differ, consume: bool] =
  let ss = traitStrs(te, name)
  ("Unshared:Distinct" in ss, "Unshared:Consumes" in ss)
type Occ = tuple[text: string, spots: seq[int]]

proc distinctSpots(sets: seq[seq[int]]): bool =
  var used = initHashSet[int]()
  proc go(i: int): bool =
    if i == sets.len: return true
    for x in sets[i]:
      if x notin used:
        used.incl x
        if go(i + 1): return true
        used.excl x
    false
  go(0)

proc occFits(prev: seq[Occ]; o: Occ; rule: tuple[differ, consume: bool]): bool =
  if rule.differ:
    for p in prev:
      if p.text == o.text: return false
  if rule.consume:
    if o.spots.len == 0: return false
    var sets: seq[seq[int]]
    for p in prev: sets.add p.spots
    sets.add o.spots
    if not distinctSpots(sets): return false
  true

proc occsFit(c: TCtx; name: string; prev: seq[Occ]; o: Occ): bool =
  let said = traitStrs(c.te, name)
  if not choosesSharing(c.te, name): return occFits(prev, o, occRule(c.te, name))
  let was = aboutMark
  aboutMark = name
  defer: aboutMark = was
  let rows = markRows(c.te, name)
  for s in sharings:
    if s.unshared and not unsharedTok(c.te, name): continue
    if "Unshared" in said and not s.unshared: continue
    if ("Unshared:Distinct" in said and not s.differ) or ("Unshared:Consumes" in said and not s.consume): continue
    if not s.unshared and prev.anyIt(it.text != o.text): continue
    sharing[name] = s
    var ok = true
    var before: seq[Occ]
    for x in prev & @[o]:
      if not occFits(before, x, (s.differ, s.consume)): ok = false
      before.add x
      for item in c.te.lookupTraits(name).get(@[]):
        if ok and item.kind == trMember and item.marks:
          ok = itemHolds(c, item, x.text, item.neg and numberToken(c.te, name))
      for j in rows:
        if ok:
          let v = try: c.evalBinds(j, @[(name, relValue(c, name, typedCapture(c.te, x.text, name))),
                                        (lenKey(name), newStr(x.text))])
                  except RtError: nil
          ok = v != nil and v.kind == vkBool and v.b
      if not ok: break
    sharing.del name
    if ok: return true
  false

type
  MFrame = ref object
    items: seq[Value]
    tok: string
    openPos: int
    parent: MFrame
    parentIdx: int
    ends: ptr seq[int]
  MState = object
    tmpl: ptr seq[Value]
    bestEnd, stop, far: int
    edges: seq[Edge]
    bestCaps: Captures
    res: Captures
    occs: Table[string, seq[Occ]]
    caps: seq[tuple[tok, text: string, at: int, skip: Trait]]

proc itemLen(st: MState; f: MFrame): int {.inline.} =
  if f.isNil: st.tmpl[].len else: f.items.len

proc itemAt(st: MState; f: MFrame; i: int): Value {.inline.} =
  if f.isNil: st.tmpl[][i] else: f.items[i]

proc groupSidesOK(c: TCtx; input: string; s, e: int; name: string): bool

proc instanceAt(c: TCtx; input: string; s, e: int; y: string; patterned: bool): bool =
  fitsAt(c, input, s, e, y) and groupSidesOK(c, input, s, e, y) and
    (not patterned or matchLang(c, input, s, @[newToken(y)], stop = e).matched)

proc cutsInstance(c: TCtx; input: string; at: int; y: string; patterned: bool): bool =
  var s = at
  while s > 0 and input[s - 1] notin wsChars: dec s
  var e = at
  while e < input.len and input[e] notin wsChars: inc e
  s < at and at < e and instanceAt(c, input, s, e, y, patterned) and
    not instanceAt(c, "." & input[s ..< e] & ".", 1, 1 + e - s, y, patterned)

proc needsSide(c: TCtx; input: string; s, e: int; name: string; left: bool): bool =
  let piece = input[s ..< e]
  let patterned = mayHavePattern(c, name) and tokenPattern(c, name).ok
  proc beside(x: string): bool =
    if left: instanceAt(c, x & piece, x.len, x.len + piece.len, name, patterned)
    else: instanceAt(c, piece & x, 0, piece.len, name, patterned)
  beside(" ") and not beside(".")

proc instanceReach(c: TCtx; input: string; s, far: int; y: string; patterned: bool): int =
  let content = getContentTraits(c.te, y)
  if content.len == 0 or patterned: return far
  result = s
  for tr in content: result = max(result, min(far, s + captureWithTrait(input, s, tr).len))

proc instanceEnds(c: TCtx; input: string; s, far: int; y: string; patterned: bool): seq[int] =
  if s >= far: return
  let starts = charStarts(input[s ..< instanceReach(c, input, s, far, y, patterned)])
  for k in countdown(starts.high, 1):
    if instanceAt(c, input, s, s + starts[k], y, patterned): result.add s + starts[k]

proc bounded(c: TCtx; input: string; s, e: int; y: string; left: bool): bool =
  let patterned = mayHavePattern(c, y) and tokenPattern(c, y).ok
  for k in s .. e:
    let (a, b) = if left: (s, k) else: (k, e)
    if a == b or not wordSides(input, a, b): continue
    if instanceAt(c, input, a, b, y, patterned): return needsSide(c, input, a, b, y, left)
  false

proc mostOf(t: Trait): int =
  result = high(int)
  for b in t.cbounds:
    let n = case b.op
            of "<": ceil(b.n) - 1
            of "\\leq", "\\le", "=": floor(b.n)
            else: continue
    result = min(result, (if n < 0: 0 elif n > 1e15: high(int) else: int(n)))

proc runEnds(c: TCtx; input: string; s, far: int; t: Trait): seq[int] =
  let y = t.countTok
  let patterned = mayHavePattern(c, y) and tokenPattern(c, y).ok
  let shared = not unsharedTok(c.te, y)
  let most = mostOf(t)
  result.add s
  var first = ""
  var pos = s
  var gap = 0
  var right = false
  var k = 0
  while k < most:
    let ends = instanceEnds(c, input, pos, far, y, patterned)
    if ends.len == 0: return
    let left = gap > 0 and needsSide(c, input, pos, ends[0], y, true)
    if gap == 1 and not (left or right) or gap == 2 and not (left and right): return
    if k == 0: first = input[pos ..< ends[0]]
    for e in ends:
      if not shared or k == 0 or input[pos ..< e] == first: result.add e
    if shared and input[pos ..< ends[0]] != first: return
    right = needsSide(c, input, pos, ends[0], y, false)
    pos = ends[0]
    gap = 0
    while pos < far and gap < 2 and input[pos] in wsChars:
      inc pos
      inc gap
    inc k

proc runHolds(c: TCtx; captured: string; t: Trait): bool =
  if t.isNil: return false
  let whole = if place.text != nil and place.text[].continuesWith(captured, place.at): place
              else: (unsafeAddr captured, 0)
  let far = whole.at + captured.len
  far in runEnds(c, whole.text[], whole.at, far, t)

proc countHolds(c: TCtx; captured: string; t: Trait): bool =
  let y = t.countTok
  let shared = not unsharedTok(c.te, y)
  let spots = choosesSharing(c.te, y) or occRule(c.te, y).consume
  let starts = charStarts(captured)
  let patterned = mayHavePattern(c, y) and tokenPattern(c, y).ok
  let whole = if place.text != nil and place.text[].continuesWith(captured, place.at): place
              else: (unsafeAddr captured, 0)
  var occs: seq[Occ]
  var first = ""
  var k = 0
  var i = 0
  while i < starts.len - 1:
    let pos = starts[i]
    var best = -1
    let far = instanceReach(c, whole.text[], whole.at + pos, whole.at + captured.len, y, patterned)
    for j in countdown(starts.len - 1, i + 1):
      let (s, e) = (whole.at + pos, whole.at + starts[j])
      if e > far: continue
      if instanceAt(c, whole.text[], s, e, y, patterned):
        best = j
        break
    if best < 0:
      inc i
      continue
    let p = captured[pos ..< starts[best]]
    if shared:
      if k == 0: first = p
      elif p != first: return false
    else:
      let o: Occ = (p, if spots: spotsOf(c, p, y) else: @[])
      if not occsFit(c, y, occs, o): return false
      occs.add o
    inc k
    i = best
  countBoundsHold(c, t, k) and not cutsInstance(c, whole.text[], whole.at, y, patterned) and
    not cutsInstance(c, whole.text[], whole.at + captured.len, y, patterned)

proc groupSidesOK(c: TCtx; input: string; s, e: int; name: string): bool =
  if wordSides(input, s, e): return true
  let captured = input[s ..< e]
  for g in contentGroups(c.te, name):
    var ok = false
    for tr in g:
      if isWordish(tr): continue
      if captureWithTrait(captured, 0, tr) == captured:
        ok = true
        break
    if not ok: return false
  true

proc groupValue(c: TCtx; captured, tok: string; alts: seq[seq[Value]]): Value =
  for alt in alts:
    let own = alt.filterIt(it.kind != vkType or it.typeName != besideWord)
    if own.len != 1: continue
    let p = own[0]
    case p.kind
    of vkNumSet, vkInt, vkFloat:
      if numberHolds(c, captured, p): return captureToValue(captured)
    of vkType:
      if p.typeName == "Int" and typeFull(captured, "Int"):
        let x = textValue(captured)
        if x != nil and x.kind == vkInt: return x
      elif p.typeName in ["Float", "f64"] and typeFull(captured, "Float"):
        try: return newFloat(parseFloat(captured))
        except ValueError: discard
    of vkToken:
      if patternDepth < maxPatternDepth and validateCapture(c, captured, p.tok):
        inc patternDepth
        defer: dec patternDepth
        var v: Value = nil
        if mayHavePattern(c, p.tok):
          let tp = tokenPattern(c, p.tok)
          if tp.ok: v = groupValue(c, captured, p.tok, tp.alts)
        if v.isNil: v = typedCapture(c.te, captured, p.tok)
        if v.isNumeric: return v
    else: discard
  typedCapture(c.te, captured, tok)

type End = tuple[at: int, word: bool]

proc seqEnds(c: TCtx; input: string; s: int; parts: seq[Value]): seq[End]
proc mergeEnds(c: TCtx; input: string; s: int; m: Value): seq[End]

proc partEnds(c: TCtx; input: string; s: int; p: Value): seq[End] =
  case p.kind
  of vkStr:
    if s + p.s.len <= input.len and input.continuesWith(p.s, s): result.add (s + p.s.len, false)
  of vkInt, vkFloat, vkNumSet:
    for e in numberEnds(c, input, s, p): result.add (e, false)
  of vkType:
    case p.typeName
    of "IdentBoundary":
      if isIdentBoundary(input, s): result.add (s, false)
    of "StartOfLine":
      if s == 0 or input[s - 1] == '\n': result.add (s, false)
    of "EndOfLine":
      if s >= input.len or input[s] == '\n': result.add (s, false)
    of besideWord: result.add (s, true)
    else:
      let word = isWordish(p.typeName)
      if p.typeName.startsWith("Mix:"):
        for e in s + 1 .. s + mixChars(input, s, mixClasses(p.typeName)):
          if typeFull(input[s ..< e], p.typeName): result.add (e, word)
      elif p.typeName in contentClasses:
        let run = captureWithTrait(input, s, (if p.typeName == "f64": "Float" else: p.typeName))
        for e in s + 1 .. s + run.len:
          if typeFull(input[s ..< e], p.typeName): result.add (e, word)
  of vkToken:
    if validateCapture(c, "", p.tok): result.add (s, false)
    for e in charStarts(input[s .. ^1]):
      if e > 0 and fitsAt(c, input, s, s + e, p.tok):
        result.add (s + e, needsSide(c, input, s, s + e, p.tok, true))
  of vkList:
    if p.isMerge: result = mergeEnds(c, input, s, p)
    elif p.isTemplate: result = seqEnds(c, input, s, p.items)
  else: discard

proc mergeEnds(c: TCtx; input: string; s: int; m: Value): seq[End] =
  for order in [@[m.items[0], m.items[1]], @[m.items[1], m.items[0]]]:
    for e in seqEnds(c, input, s, order):
      if e notin result: result.add e

proc seqEnds(c: TCtx; input: string; s: int; parts: seq[Value]): seq[End] =
  var cur: seq[End] = @[(s, false)]
  for p in parts:
    var nxt: seq[End]
    for x in cur:
      for e in partEnds(c, input, x.at, p):
        let y: End = (e.at, x.word or e.word)
        if y notin nxt: nxt.add y
    cur = nxt
    if cur.len == 0: break
  cur

proc stepLang(c: TCtx; st: var MState; input: string; f: MFrame; idx, cursor: int) =
  if idx >= st.itemLen(f):
    if f.isNil:
      if cursor > st.far or (st.stop >= 0 and cursor != st.stop): return
      for r in allRelations(c.te):
        var binds: seq[(string, Value)]
        for tok in r.relToks:
          if st.res.hasKey(tok): binds.add (tok, st.res[tok])
        if binds.len > 0:
          for tok in r.relMay:
            if st.res.hasKey(tok): binds.add (tok, st.res[tok])
        if binds.len > 0 and not relHolds(c, r, binds, final = true): return
      if lensPending:
        lensFinal = true
        var held = true
        for cap in st.caps:
          if not inPlace((unsafeAddr input, cap.at), lensHold(c, cap.text, cap.tok, cap.skip)): held = false
        lensFinal = false
        if not held: return
      if cursor > st.bestEnd:
        st.bestEnd = cursor
        st.bestCaps = st.res
        st.edges.setLen 0
        for cap in st.caps: st.edges.add (cap.tok, cap.at, cap.at + cap.text.len)
      return
    if cursor notin f.ends[]: f.ends[].add cursor
    return
  if cursor > st.far: return
  let item = st.itemAt(f, idx)
  template next(cur: int) =
    stepLang(c, st, input, f, idx + 1, cur)
  template bindNext(name: string; v: Value; cur: int; capText: string; skip: Trait = nil; at = cursor) =
    block:
      let vv = v
      let rule = occRule(c.te, name)
      let choose = choosesSharing(c.te, name)
      let keep = rule.differ or rule.consume or choose
      var fits = true
      if keep:
        let text = textOf(vv)
        let o: Occ = (text, if rule.consume or choose: spotsOf(c, text, name) else: @[])
        fits = occsFit(c, name, st.occs.getOrDefault(name), o)
        if fits: st.occs.mgetOrPut(name, @[]).add o
      if fits:
        let occ = f.isNil and unsharedTok(c.te, name)
        let had = st.res.hasKey(name)
        let old = if had: st.res[name] else: nil
        if not (occ and had): st.res[name] = vv
        if occ: st.res[occKey(name, idx)] = vv
        let lk = lenKey(name)
        let oldLen = st.res.getOrDefault(lk)
        st.res[lk] = newStr(capText)
        st.caps.add (name, capText, at, skip)
        next(cur)
        discard st.caps.pop
        if oldLen != nil: st.res[lk] = oldLen
        else: st.res.del lk
        if occ: st.res.del occKey(name, idx)
        if had: st.res[name] = old
        else: st.res.del name
        if keep: discard st.occs[name].pop
  if item.kind == vkToken:
    let posAssert = isPositionAssertion(c.te, item.tok)
    if posAssert.isSome:
      case posAssert.get
      of "IdentBoundary":
        if isIdentBoundary(input, cursor): next(cursor)
        return
      of "StartOfLine":
        if not (cursor != 0 and (cursor == 0 or input[cursor - 1] != '\n')): next(cursor)
        return
      of "EndOfLine":
        if not (cursor < input.len and input[cursor] != '\n'): next(cursor)
        return
      else: discard
    if mayHavePattern(c, item.tok):
      let pat = tokenPattern(c, item.tok)
      if pat.ok:
        let tokenName = item.tok
        if st.res.hasKey(tokenName) and not unsharedTok(c.te, tokenName):
          let expected = textOf(st.res[tokenName])
          if expected.len == 0 or (cursor + expected.len <= input.len and
                                   input.continuesWith(expected, cursor)):
            next(cursor + expected.len)
          return
        var g = f
        while g != nil:
          if g.tok == tokenName and g.openPos == cursor: return
          g = g.parent
        var ends: seq[int]
        for alt in pat.alts:
          let fr = MFrame(items: alt, tok: tokenName, openPos: cursor, parent: f,
                          parentIdx: idx + 1, ends: addr ends)
          stepLang(c, st, input, fr, 0, cursor)
        ends.sort(proc (a, b: int): int = cmp(b, a))
        for e in ends:
          let captured = input[cursor ..< e]
          if not fitsAt(c, input, cursor, e, tokenName, (if pat.exact: pat.trait else: nil)): continue
          if not groupSidesOK(c, input, cursor, e, tokenName): continue
          bindNext(tokenName, groupValue(c, captured, tokenName, pat.alts), e, captured,
                   (if pat.exact: pat.trait else: nil))
        return
  case item.kind
  of vkType:
    let tn = item.typeName
    case tn
    of "IdentBoundary":
      if isIdentBoundary(input, cursor): next(cursor)
      return
    of "StartOfLine":
      if cursor == 0 or input[cursor - 1] == '\n': next(cursor)
      return
    of "EndOfLine":
      if cursor >= input.len or input[cursor] == '\n': next(cursor)
      return
    of besideWord:
      if wordSides(input, f.openPos, cursor): next(cursor)
      return
    else: discard
    let mix = tn.startsWith("Mix:")
    if tn notin contentClasses and not mix: return
    let word = isWordish(tn)
    if word and cursor > 0 and input[cursor - 1] notin wsChars: return
    let n = if mix: mixChars(input, cursor, mixClasses(tn))
            else: captureWithTrait(input, cursor, (if tn == "f64": "Float" else: tn)).len
    for k in countdown(n, 1):
      let e = cursor + k
      if not typeFull(input[cursor ..< e], tn): continue
      if word and not wordSides(input, cursor, e): continue
      next(e)
    return
  of vkNumSet, vkInt, vkFloat:
    let ends = numberEnds(c, input, cursor, item)
    for k in countdown(ends.len - 1, 0):
      next(ends[k])
    return
  of vkList:
    if not item.isMerge: return
    var ends: seq[int]
    for e in mergeEnds(c, input, cursor, item):
      if e.at notin ends and (not e.word or wordSides(input, cursor, e.at)): ends.add e.at
    ends.sort(proc (a, b: int): int = cmp(b, a))
    for e in ends:
      next(e)
    return
  of vkStr, vkToken: discard
  else: return
  var isAnchor = false
  var anchorVal = ""
  var isLiteralToken = false
  if item.kind == vkStr:
    isAnchor = true
    anchorVal = item.s
  elif item.kind == vkToken:
    let lit = resolveTraitToLiteral(c, item.tok)
    if lit.isSome:
      isAnchor = true
      anchorVal = lit.get
      isLiteralToken = true
  if isAnchor:
    if anchorVal.len == 0:
      next(cursor)
    elif cursor + anchorVal.len <= input.len and input.continuesWith(anchorVal, cursor):
      if isLiteralToken:
        if fitsAt(c, input, cursor, cursor + anchorVal.len, item.tok) and
           groupSidesOK(c, input, cursor, cursor + anchorVal.len, item.tok):
          bindNext(item.tok, typedCapture(c.te, anchorVal, item.tok), cursor + anchorVal.len, anchorVal)
      else: next(cursor + anchorVal.len)
    return
  if item.kind != vkToken:
    fail("A template holds " & display(item) & ", which is neither text nor a token: " &
         "a template is made of text and tokens only.")
  let tokenName = item.tok
  if st.res.hasKey(tokenName) and not unsharedTok(c.te, tokenName):
    let expected = textOf(st.res[tokenName])
    if expected.len > 0 and cursor + expected.len <= input.len and
       input.continuesWith(expected, cursor):
      next(cursor + expected.len)
    elif expected.len == 0:
      next(cursor)
    return
  let contentTraits = getContentTraits(c.te, tokenName)
  if contentTraits.len > 0:
    var caps: seq[string]
    for tr in contentTraits:
      let run = captureWithTrait(input, cursor, tr)
      for k in countdown(run.len, 1):
        let captured = run[0 ..< k]
        if k < run.len and captureWithTrait(captured, 0, tr) != captured: continue
        var seen = false
        for x in caps:
          if x.len == captured.len:
            seen = true
            break
        if seen: continue
        if not fitsAt(c, input, cursor, cursor + k, tokenName): continue
        if not groupSidesOK(c, input, cursor, cursor + k, tokenName): continue
        caps.add captured
    caps.sort(proc (a, b: string): int = cmp(b.len, a.len))
    for cap in caps:
      bindNext(tokenName, typedCapture(c.te, cap, tokenName), cursor + cap.len, cap)
    return
  if grantOf(c, tokenName) == grNever:
    allRead(c.te, tokenName)
    return
  let (runs, alone, free) = runsOf(c, tokenName)
  var ends, ofRuns: seq[int]
  if runs.len > 0 and not free:
    for t in runs:
      for e in runEnds(c, input, cursor, st.far, t):
        if e notin ofRuns: ofRuns.add e
  if runs.len > 0 and not free and alone: ends = ofRuns
  else:
    for k in charStarts(input[cursor ..< st.far]): ends.add cursor + k
  ends.sort(proc (a, b: int): int = cmp(b, a))
  for upTo in ends:
    if not fitsAt(c, input, cursor, upTo, tokenName): continue
    var (s, e) = (cursor, upTo)
    if upTo notin ofRuns:
      for t in runs:
        if e - s > 1 and input[e - 1] in wsChars and bounded(c, input, s, e - 1, t.countTok, false) and
           fitsAt(c, input, s, e - 1, tokenName): dec e
        if e - s > 1 and input[s] in wsChars and bounded(c, input, s + 1, e, t.countTok, true) and
           fitsAt(c, input, s + 1, e, tokenName): inc s
    let captured = input[s ..< e]
    bindNext(tokenName, typedCapture(c.te, captured, tokenName), upTo, captured, at = s)

proc matchLang*(c: TCtx; input: string; startCursor: int; tmpl: seq[Value]; stop = -1): Match =
  inc patternDepth
  inc matchDepth
  defer:
    dec patternDepth
    dec matchDepth
  if patternDepth > maxPatternDepth:
    fail("A token's description leads to itself " & $maxPatternDepth & " times over while one " &
         "text is matched (a token described by a list that holds the token itself, or a " &
         "token that is what another such token may be): matching cannot end.")
  var st = MState(tmpl: unsafeAddr tmpl, bestEnd: -1, stop: stop,
                  far: (if stop >= 0: stop else: input.len), res: initTable[string, Value]())
  let savedRes = curRes
  let savedToks = curToks
  let savedLens = (curLens, openHolds, lensPending, lensFinal, isNumber, inNumber)
  isNumber = false
  inNumber = false
  curRes = addr st.res
  curLens = addr st.res
  openHolds = false
  lensPending = false
  lensFinal = false
  curToks = initHashSet[string]()
  for it in tmpl:
    if it.kind == vkToken: curToks.incl it.tok
  defer:
    curRes = savedRes
    curToks = savedToks
    (curLens, openHolds, lensPending, lensFinal, isNumber, inNumber) = savedLens
  stepLang(c, st, input, nil, 0, startCursor)
  if st.bestEnd < 0: return (false, startCursor, initTable[string, Value](), @[])
  (true, st.bestEnd, st.bestCaps, st.edges)

proc withBoundaries*(c: TCtx; input: string; start: int; m: Match): (int, int) =
  result = (start, m.newCursor)
  if m.newCursor == start: return
  let lead = start > 0 and input[start - 1] in wsChars
  let trail = m.newCursor < input.len and input[m.newCursor] in wsChars
  if not (lead or trail): return
  let was = (curRes, curLens)
  curRes = unsafeAddr m.captures
  curLens = curRes
  defer: (curRes, curLens) = was
  for x in m.edges:
    if x.at == x.upTo: continue
    if lead and x.at == start and result[0] == start and needsSide(c, input, x.at, x.upTo, x.tok, true):
      dec result[0]
    if trail and x.upTo == m.newCursor and result[1] == m.newCursor and
       needsSide(c, input, x.at, x.upTo, x.tok, false):
      inc result[1]

proc capAt*(caps: Captures; tok: string; i: int): Value =
  let k = occKey(tok, i)
  if caps.hasKey(k): caps[k]
  elif caps.hasKey(tok): caps[tok]
  else: nil

proc orderedCaptures*(tmpl: seq[Value]; caps: Captures): Value =
  var row: seq[Value]
  for i, item in tmpl:
    if item.kind == vkToken:
      let v = capAt(caps, item.tok, i)
      if v != nil: row.add v
  newList(row)

proc emptyMatch(what, input: string; at: int) {.noreturn.} =
  fail("\\operatorname{scan}: the template " & what & " matches empty text (at character " &
       $(charCount(input[0 ..< at]) + 1) & " of the text), so scan would find that same match " &
       "again and again without end. A template used to scan must take at least one " &
       "character wherever it matches; here every item in it can take none (a token " &
       "that may be empty, \\lor \\varnothing or \\in (\\#(Y) < 3), and finds nothing, empty text, " &
       "or a position such as a word boundary).")

proc windowedFinds*(text: string; sub, sup: int; reverse: bool;
                    at: proc(pos: int): (int, int)): seq[(int, int)] =
  let ci = charIndex(text)
  let n = ci.count
  let width = if sup > 0: sup else: n + 1
  let step = if sup > 0: sub else: n + 1
  var seen = initHashSet[(int, int)]()
  if not reverse:
    var passStart = 0
    while passStart < n:
      var cursor = ci.starts[passStart]
      let limit = ci.starts[min(passStart + width, n)]
      while cursor < limit:
        let (s, e) = at(cursor)
        if e > cursor:
          if not seen.containsOrIncl((s, e)): result.add((s, e))
          cursor = ci.startAtOrAfter(e)
        else:
          cursor = ci.starts[ci.indexOf(cursor) + 1]
      passStart += step
    result.sort(proc(x, y: (int, int)): int = cmp(x, y))
  else:
    var passEnd = n
    while passEnd > 0:
      let low = if passEnd - width < 0: -1 else: ci.starts[passEnd - width]
      var rightLimit = ci.starts[passEnd]
      while rightLimit > max(low, 0):
        let (s, e) = at(rightLimit)
        if s < 0 or e <= low: break
        if not seen.containsOrIncl((s, e)): result.add((s, e))
        rightLimit = s
      passEnd -= step
    result.sort(proc(x, y: (int, int)): int =
      if x[1] != y[1]: cmp(y[1], x[1]) else: cmp(x[0], y[0]))

proc endingLast*(c: TCtx; input: string; tmpl: seq[Value]; upTo: int): tuple[start: int, m: Match] =
  let ci = charIndex(input)
  for k in countdown(ci.indexOf(upTo), 1):
    for start in ci.starts[0 ..< k]:
      let m = matchLang(c, input, start, tmpl, stop = ci.starts[k])
      if m.matched: return (start, m)
  (-1, (false, 0, initTable[string, Value](), @[]))

proc scanText*(c: TCtx; input: string; tmpl: seq[Value]; sub, sup: int;
               what: string): Value =
  if tmpl.len == 0: return newList(@[])
  let was = wholeOnly
  wholeOnly = false
  defer: wholeOnly = was
  var caps = initTable[(int, int), Value]()
  proc at(cursor: int): (int, int) =
    let m = matchLang(c, input, cursor, tmpl)
    if not m.matched: return (cursor, cursor)
    if m.newCursor == cursor: emptyMatch(what, input, cursor)
    result = (cursor, withBoundaries(c, input, cursor, m)[1])
    caps[result] = orderedCaptures(tmpl, m.captures)
  var results: seq[Value]
  for f in windowedFinds(input, sub, sup, false, at): results.add caps[f]
  newList(results)

proc revscanText*(c: TCtx; input: string; tmpl: seq[Value]; sub, sup: int): Value =
  if tmpl.len == 0: return newList(@[])
  let was = wholeOnly
  wholeOnly = false
  defer: wholeOnly = was
  var caps = initTable[(int, int), Value]()
  proc at(rightLimit: int): (int, int) =
    let (start, m) = endingLast(c, input, tmpl, rightLimit)
    if start < 0: return (-1, -1)
    result = (withBoundaries(c, input, start, m)[0], m.newCursor)
    caps[result] = orderedCaptures(tmpl, m.captures)
  var results: seq[Value]
  for f in windowedFinds(input, sub, sup, true, at): results.add caps[f]
  newList(results)

proc capText(v: Value): string =
  case v.kind
  of vkStr: v.s
  of vkInt: $v
  of vkFloat: plainFloat(v.f)
  else: display(v)

proc emitWithTemplate*(tmpl: seq[Value]; caps: Captures): string =
  for i, item in tmpl:
    if item.kind == vkStr: result.add item.s
    elif item.kind == vkToken:
      let v = capAt(caps, item.tok, i)
      if v != nil: result.add capText(v)

proc scalarKey(v: Value): string =
  case v.kind
  of vkInt, vkFloat:
    let f = v.toFloat
    if f != f: return "n:nan"
    if f == trunc(f) and abs(f) < 9.0e18: return "n:" & $int64(f)
    "n:" & $f
  of vkBool: "b:" & (if v.b: "true" else: "false")
  of vkStr: "s:" & v.s
  of vkNone: "0:"
  else: "?:" & $v

proc translateRow*(c: TCtx; row: seq[Value]; tmpl: seq[Value]): Value =
  var toks: seq[tuple[tok: string, at: int]]
  for i, item in tmpl:
    if item.kind == vkToken: toks.add (item.tok, i)
  if row.len != toks.len: return newNone()
  var caps = initTable[string, Value]()
  var occs = initTable[string, seq[Occ]]()
  for i, t in toks:
    let cv = row[i]
    if cv.isNil: return newNone()
    if not validateCapture(c, capText(cv), t.tok): return newNone()
    let rule = occRule(c.te, t.tok)
    if rule.differ or rule.consume or choosesSharing(c.te, t.tok):
      let text = capText(cv)
      let o: Occ = (text, if rule.consume or choosesSharing(c.te, t.tok): spotsOf(c, text, t.tok) else: @[])
      if not occsFit(c, t.tok, occs.getOrDefault(t.tok), o): return newNone()
      occs.mgetOrPut(t.tok, @[]).add o
    if unsharedTok(c.te, t.tok):
      caps[occKey(t.tok, t.at)] = cv
      if not caps.hasKey(t.tok): caps[t.tok] = cv
    elif caps.hasKey(t.tok):
      if scalarKey(caps[t.tok]) != scalarKey(cv): return newNone()
    else:
      caps[t.tok] = cv
  newStr(emitWithTemplate(tmpl, caps))
