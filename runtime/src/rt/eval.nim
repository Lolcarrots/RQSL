import std/[sequtils, tables, math, strutils, sets, json, options, os, atomics, locks, algorithm, heapqueue]
import values, ir, fmath, builtins, num, bignum, traits, matching, evaluators, fromjson, chars, bullet, exactconst, series, par, odesolve
import intervals
import rounded_special, rng
from rounded_math import CRUndecided
from std/unicode import runes, `$`

type
  Unsupported* = object of CatchableError
  CannotWorkOut* = object of Unsupported

  SysToken* = object
    name*: string
    family*: bool
    count*: int

  SysRow* = object
    target*, rate*: Node
    targetJson*: JsonNode

  SysDef* = object
    tokens*: seq[SysToken]
    rows*: seq[SysRow]

  FuncDef* = ref object
    params*: seq[string]
    paramTypes*: seq[string]
    body*: Node
    returnType*: string
    registered*: Atomic[bool]

  Scope* = ref object
    vars*: Table[string, Value]
    parent*: Scope
    isGlobal*: bool
    phIter*: bool
    rowStep*: int
    subst*: seq[tuple[n: Node, v: Value]]

  StmtCtx* = ref object
    root*: Node
    scope*: Scope
    ready*, computing*: bool
    limits*: bool
    allowed*: Table[string, HashSet[int]]
    dead*: Table[string, HashSet[int]]

  Runtime* = ref object
    globals*: Scope
    funcs*: TableRef[string, FuncDef]
    stmt*: StmtCtx
    inDefinition*: bool
    traits*: TraitEnv
    evalRec*: EvalRec
    defBodies*: TableRef[string, Node]
    systems*: TableRef[string, SysDef]
    evaluators*: TableRef[string, bool]
    maybeAt*: Node
    describedAs*: TableRef[string, seq[JsonNode]]

const windowFunctions = ["\\operatorname{scan}", "\\operatorname{revscan}"]

const powerOnName* = ["\\sin", "\\cos", "\\tan", "\\cot", "\\sec", "\\csc", "\\sinh", "\\cosh", "\\tanh", "\\ln",
                      "\\log", "\\lg"]

var compiledMode* = false

proc cannotUse*(what: string) {.noreturn.} =
  raise newException(Unsupported, what)

proc cannotWorkOut*(what: string) {.noreturn.} =
  raise newException(CannotWorkOut, what)

proc cannotUseText*(e: ref Unsupported): string =
  if e of CannotWorkOut: e.msg & ": this cannot be worked out exactly."
  else: e.msg & " cannot be used here."

proc reraise*(e: ref Unsupported; msg: string) {.noreturn.} =
  if e of CannotWorkOut: cannotWorkOut(msg) else: cannotUse(msg)

proc newScope*(parent: Scope = nil): Scope = Scope(parent: parent)

var traceOn* = false
var traceGlobals*: Scope
var traceUnit* = ""
var traceLines*: seq[string]

proc traceRead*(what, name: string) =
  traceLines.add traceUnit & "\t" & what & "\t" & name

proc lookup*(sc: Scope; name: string): Value =
  var s {.cursor.} = sc
  while s != nil:
    if s.isGlobal:
      s.vars.withValue(name, v):
        if v[] != nil:
          if traceOn and s == traceGlobals: traceRead("read", name)
          return v[]
    else:
      s.vars.withValue(name, v):
        if traceOn and s == traceGlobals: traceRead("read", name)
        return v[]
    s = s.parent
  if traceOn and sc != nil: traceRead("miss", name)
  nil

proc define*(sc: Scope; name: string; v: Value) =
  if traceOn and sc == traceGlobals: traceRead("define", name)
  sc.vars[name] = v

proc forTask*(rt: Runtime): Runtime =
  result = Runtime()
  result[] = rt[]
  result.maybeAt = nil

proc funcOf*(rt: Runtime; name: string): FuncDef =
  let f = rt.funcs.getOrDefault(name, nil)
  if f != nil and f.registered.load(moAcquire): f else: nil

proc hasFunc*(rt: Runtime; name: string): bool {.inline.} = rt.funcOf(name) != nil

proc eval*(rt: Runtime; n: Node; sc: Scope): Value

proc evalMaybe*(rt: Runtime; n: Node; sc: Scope): Value =
  var u = n
  while u != nil and u.kind == nParens: u = u.kids[0]
  if u == nil or u.kind notin {nWhen, nFallback}: return rt.eval(n, sc)
  let saved = rt.maybeAt
  rt.maybeAt = u
  try: result = rt.eval(n, sc)
  finally: rt.maybeAt = saved

proc usesNames(n: Node; names: HashSet[string]): bool

proc kidsOf*(n: Node): seq[Node] =
  for k in n.kids: result.add k
  case n.kind
  of nCall:
    result.add n.power
    result.add n.base
    result.add n.times
  of nAccess:
    for st in n.steps:
      result.add st.pos
      result.add st.cons
  of nBrace:
    for x in n.slots: result.add x
    for g in n.given: result.add g
  else: discard

proc filtersBy(n: Node; names: HashSet[string]): bool =
  if n.isNil: return false
  if n.kind == nBrace and n.given.anyIt(usesNames(it, names)): return true
  kidsOf(n).anyIt(filtersBy(it, names))

proc iterNames(v: string): array[5, string] =
  [v, "\\small{" & v & "}", "\\underparen{" & v & "}", "\\underbrack{" & v & "}",
   "\\overbrack{" & v & "}"]

proc eachTermAlone(n: Node): bool =
  n.kind in {nSum, nProd, nBigLogic, nBigFold} and filtersBy(n.kids[^1], toHashSet(iterNames(n.iterVar)))

proc evalTerm(rt: Runtime; body: Node; local: Scope; alone: bool): Value =
  let saved = rt.stmt
  if alone: rt.stmt = StmtCtx(root: body, scope: local)
  try: result = rt.evalMaybe(body, local)
  finally: rt.stmt = saved

proc typed*(v: Value; varType, name: string): Value =
  settle(v, varType, name)

proc checkPlacement(root: Node)
proc scanBuiltin(rt: Runtime; name: string; args: seq[Value]; power, base: Value;
                 sc: Scope; n: Node): Value
proc translateBuiltin(rt: Runtime; args: seq[Value]; sc: Scope; n: Node): Value
proc evalBuiltin(rt: Runtime; name: string; args: seq[Value]; sc: Scope; n: Node): Value
proc checkBuiltin(rt: Runtime; args: seq[Value]; sc: Scope; n: Node): Value
proc floatingSpots(rt: Runtime; name, style: string; sc: Scope): Value

proc withStmt*(rt: Runtime; root: Node; scope: Scope; body: proc (): Value): Value =
  checkPlacement(root)
  let saved = rt.stmt
  rt.stmt = StmtCtx(root: root, scope: scope)
  try:
    result = body()
  finally:
    rt.stmt = saved

include sets

const simMessage = "\\sim describes a token's distribution in describe: (for example " &
  "NAME \\sim \\mathcal{N}(100, 25)); it is not a test on a value"

proc matBin(op: BinOp; opText: string; left, right: Value): Value


proc chained*(n: Node): bool =
  if n.isNil or n.kind != nRel or n.ropText notin chainOps: return false
  let r = n.kids[1]
  r != nil and r.kind == nRel and not r.inParens and r.ropText in chainOps

proc inNumSet(x, s: Value): bool =
  let zero = newInt(0)
  let k = s.nsMult
  proc isZero(v: Value): bool = cmpNum(v, zero) == 0
  proc sgn(v: Value): int = cmpNum(v, zero)
  case s.nsName
  of "Q", "R": fOf(x) == fOf(x) and abs(fOf(x)) != Inf
  of "N", "W", "Z":
    if k.isZero: return s.nsName != "N" and x.isZero
    if x.isZero: return s.nsName != "N"
    if abs(fOf(x)) == Inf or fOf(x) != fOf(x): return false
    if not arith(boMod, x, k).isZero: return false
    s.nsName == "Z" or sgn(x) == sgn(k)
  else: false

proc sameElement(a, b: Value): bool =
  if a.kind == vkToken and b.kind == vkToken: return a.tok == b.tok
  sameValue(a, b)

proc memberOf(op: RelOp; left, right: Value; held = false): Value =
  let (x, s) = if op == roNi: (right, left) else: (left, right)
  var member = false
  case s.kind
  of vkDist: fail("Nothing is in a distribution: a token is given its distribution with \\sim, as in NAME \\sim \\mathcal{N}(0, 1).")
  of vkGraph: cannotUse("x \\in G, with G a graph (a graph is asked for a path, (A \\leadsto B) \\in G)")
  of vkList:
    if s.isMatrix:
      return newBool(op == roNotIn)
    for v in s.items:
      if sameElement(x, v): member = true
      if member: break
  of vkNumSet:
    member = x.isNumeric and inNumSet(x, s)
  of vkInt, vkFloat, vkStr, vkToken:
    member = (held or s.single or x.kind == vkToken and s.kind == vkToken) and sameElement(x, unflag(s))
  of vkBool: member = (held or s.single) and x.kind == vkBool and x.b == s.b
  else: member = false
  newBool(if op == roNotIn: not member else: member)

const valueRoles = ["Float", "f64", "Int", "Bool", "String", "Graph", "Distribution", "List", "System"]

proc inTypeName(x: Value; typeName: string): bool =
  case typeName
  of "Float", "f64": x.kind == vkFloat
  of "Int": x.kind == vkInt
  of "Bool": x.kind == vkBool
  of "String": x.kind == vkStr
  of "Graph": x.kind == vkGraph
  of "Distribution": x.kind == vkDist
  of "List":
    x.isList or x.single
  of "System":
    return false
  else:
    fail("\\in: a value has the role Int, Float, Bool, String, List, Graph, Distribution, " &
         "System or Originator, not " & typeText(typeName) & ".")

proc evalTypedAs*(rt: Runtime; n: Node; sc: Scope): Value

proc evalBin*(op: BinOp; opText: string; left, right: Value): Value =
  if op in setOps: return setOp(op, left, right)
  let m = matBin(op, opText, left, right)
  if m != nil: return m
  if op == boMul:
    if left.isNumeric and right.kind == vkNumSet:
      return Value(kind: vkNumSet, nsName: right.nsName, nsMult: arith(boMul, left, right.nsMult))
    if left.kind == vkNumSet and right.isNumeric:
      return Value(kind: vkNumSet, nsName: left.nsName, nsMult: arith(boMul, left.nsMult, right))
  arith(op, left, right)

proc notBeside*(v: Value) =
  if v.isList:
    fail("A list is not multiplied by writing a value right next to it: a product with a list is written with \\cdot.")

proc evalRel*(op: RelOp; left, right: Value): Value =
  case op
  of roEq: newBool(sameValue(left, right))
  of roNe: newBool(not sameValue(left, right))
  of roIn, roNotIn, roNi: memberOf(op, left, right)
  of roLt, roGt, roLe, roGe:
    if not (left.isNumeric and right.isNumeric): return newBool(false)
    let c = cmpNum(left, right)
    if c == 2: return newBool(false)
    newBool(case op
            of roLt: c < 0
            of roGt: c > 0
            of roLe: c <= 0
            else: c >= 0)
  of roSubset, roSubsetEq, roSupset, roSupsetEq: newBool(subsetRel(op, left, right))
  of roSim: fail(simMessage)

proc saysMark(j, mark: JsonNode): bool =
  let u = unwrapParensJ(j)
  if jt(u) == "LogicOp" and jop(u) == "\\land": saysMark(u{"left"}, mark) or saysMark(u{"right"}, mark)
  else: isMark(u) and unsharedForm(mark).marks.allIt(it in unsharedForm(u).marks)

proc saidShared*(rt: Runtime; tok: string; mark: JsonNode): bool =
  rt.describedAs.getOrDefault(tok).anyIt(it{"op"}.getStr == "\\in" and saysMark(it{"right"}, mark))

proc describedIn*(rt: Runtime; tok: Value; s: Value): bool =
  if tok.kind != vkToken or rt.describedAs.isNil: return false
  if s.kind == vkType and s.typeName == "Unshared":
    return rt.saidShared(tok.tok, %*{"_type": "StringLiteral", "value": "Unshared"})
  for w in rt.describedAs.getOrDefault(tok.tok):
    if w{"_type"}.getStr != "RelOp" or w{"op"}.getStr notin ["\\in", "="]: continue
    if w{"op"}.getStr == "=" and extractJsonName(w{"left"}) != tok.tok: continue
    let y = w{"right"}
    if y.isNil or namesSome(y): continue
    var yv: Value = nil
    try:
      yv = rt.eval(conv(y), rt.globals)
    except RtError:
      continue
    if s.isList and yv.isList:
      if sameValue(yv, s): return true
    elif sameElement(wholeText(unflag(yv)), wholeText(unflag(s))): return true
  false

proc tokenIs(rt: Runtime; tok, s: Value): bool

proc rel(rt: Runtime; op: RelOp; left, right: Value; held = false): Value =
  if op in {roEq, roNe} and (left.kind == vkToken or right.kind == vkToken):
    let eq = sameValue(left, right) or
             (left.kind == vkToken and rt.tokenIs(left, right)) or
             (right.kind == vkToken and rt.tokenIs(right, left))
    return newBool(if op == roEq: eq else: not eq)
  if op in {roIn, roNotIn, roNi}:
    let (x, s) = if op == roNi: (right, left) else: (left, right)
    if x.kind == vkToken and rt.describedIn(x, s):
      return newBool(op != roNotIn)
    if held: return memberOf(op, left, right, held)
  evalRel(op, left, right)

proc relAsked*(rt: Runtime; op: RelOp; left, right: Value): Value =
  let clash = case op
              of roSubset, roSubsetEq, roSupset, roSupsetEq:
                not (left.kind == vkGraph and right.kind == vkGraph) and
                  (not (left.isList or left.single) or not (right.isList or right.single))
              else: false
  if clash: return newBool(false)
  if op in {roIn, roNotIn, roNi} and (if op == roNi: left else: right).kind == vkGraph: return newBool(op == roNotIn)
  rt.rel(op, left, right)

proc isPlaceholderStyled*(style, name: string): bool

proc unparen*(n: Node): Node =
  result = n
  while result != nil and result.kind == nParens: result = result.kids[0]

proc barePosition*(n: Node): bool =
  var x = n
  while x != nil and x.kind == nParens: x = x.kids[0]
  x != nil and x.kind == nStyled and isPlaceholderStyled(x.style, x.sname)

proc relBare*(rt: Runtime; op: RelOp; left, right: Value): Value =
  if op in {roLt, roGt, roLe, roGe} and
     (left.isList or right.isList) and not (left.isMat or right.isMat):
    failOutput($left & " " & $op & " " & $right & ": a list is not above or below anything. As a " &
               "statement about the list, true or false, write it in square brackets, [LIST " & $op &
               " x] (false); to compare each element, write it in a brace, \\lbrace " &
               "LIST_{\\small{idx}} " & $op & " x \\rbrace.")
  rt.rel(op, left, right)

proc fullText(v: Value): string =
  case v.kind
  of vkStr: v.s
  of vkInt: $v
  of vkFloat: plainFloat(v.f)
  of vkList:
    if v.isTemplate: fail(templateAsText(concatJoins, v.shownTemplate))
    var s = ""
    for it in v.items: s.add fullText(it)
    s
  of vkBool, vkNone: ""
  else:
    fail(concatJoins & " (a list's elements one after " &
         "another; a truth value or none adds nothing), but one of its arguments is " &
         kindText(v) & ".")

type
  IndexedCtx = object
    f: proc (i: int) {.closure.}
    failed: ptr UncheckedArray[bool]

proc indexedBody(ctx: pointer; i: int) {.nimcall, gcsafe.} =
  let t = cast[ptr IndexedCtx](ctx)
  {.cast(gcsafe).}:
    try:
      t.f(i)
    except CatchableError, Defect:
      t.failed[i] = true

proc checkMode() =
  if modeBroken.load: fail("the processor's floating-point mode changed in a worker thread")

proc parallelIndexed*(n: int; f: proc (i: int) {.closure.}): seq[int] =
  if exactDepth > 0:
    for i in 0 ..< n:
      try: f(i)
      except CatchableError, Defect: result.add i
    return
  var failed = newSeq[bool](n)
  var ctx = IndexedCtx(f: f, failed: cast[ptr UncheckedArray[bool]](addr failed[0]))
  parallelFor(n, indexedBody, addr ctx)
  checkMode()
  for i in 0 ..< n:
    if failed[i]: result.add i

const
  parMatWork* = 20_000
  parListLen* = 50_000
  parRowsMin* = 16

include linalg
include stats
include dist

proc realArg(name: string; x: float64; ok: bool): float64 =
  if not ok: notReal(name & "(" & fmtFloat(x) & ")")
  x

proc evalPureBuiltin(name: string; args: seq[Value]; base: Value; handled: var bool): Value =
  handled = true
  case name
  of "\\operatorname{concat}":
    var s = ""
    for a in args: s.add fullText(a)
    newStr(s)
  of "\\arcsin":
    let x = fOf(args[0])
    newFloat(fasin(realArg(name, x, not (abs(x) > 1.0))))
  of "\\arccos":
    let x = fOf(args[0])
    newFloat(facos(realArg(name, x, not (abs(x) > 1.0))))
  of "\\ln":
    let x = fOf(args[0])
    if x == 0.0: undefinedResult(name & "(" & $args[0] & ")")
    newFloat(fln(realArg(name, x, not (x < 0.0))))
  of "\\lg":
    let x = fOf(args[0])
    if x == 0.0: undefinedResult(name & "(" & $args[0] & ")")
    newFloat(flog2(realArg(name, x, not (x < 0.0))))
  of "\\log":
    let x = fOf(args[0])
    discard realArg(name, x, not (x < 0.0))
    if x == 0.0:
      undefinedResult(name & (if base != nil: "_{" & $base & "}" else: "") & "(" & $args[0] & ")")
    if base != nil:
      let b = fOf(base)
      if b < 0.0: notReal("\\log_{" & fmtFloat(b) & "}")
      if b == 0.0: undefinedResult("\\log_{0} divides by \\ln 0")
      if b == 1.0:
        divisionByZero("\\log_{1} divides by \\ln 1, which is 0")
      return newFloat(flogBase(x, b))
    newFloat(flog10(x))
  of "\\cot", "\\sec", "\\csc":
    let x = fOf(args[0])
    let (d, under) = case name
                     of "\\cot": (ftan(x), "\\tan")
                     of "\\sec": (fcos(x), "\\cos")
                     else: (fsin(x), "\\sin")
    if d == 0.0:
      let xs = $numOf(args[0])
      divisionByZero(name & "(" & xs & ") is 1 divided by " & under & "(" & xs & "), which is 0")
    newFloat(1.0 / d)
  of "\\iota":
    let n = max(0'i64, wholeOf(args[0], "\\iota"))
    var xs = newSeqOfCap[Value](n)
    for k in 1'i64 .. n: xs.add newInt(k)
    newList(xs)
  of "\\min", "\\max":
    let isMin = name == "\\min"
    let xs = if args.len == 1 and args[0].isList: args[0].items else: args
    if xs.len == 0:
      undefinedResult((if isMin: "the smallest" else: "the largest") &
                      " value of an empty list (" & name & " needs at least one value)")
    var best = numOf(xs[0])
    var anyFloat = best.kind == vkFloat
    for k in 1 ..< xs.len:
      let x = numOf(xs[k])
      if x.kind == vkFloat: anyFloat = true
      let c = cmpNum(x, best)
      if c == 2:
        best = newFloat(NaN)
        break
      if (isMin and c < 0) or (not isMin and c > 0): best = x
    if anyFloat and best.kind == vkInt: newFloat(fOf(best)) else: best
  of "\\operatorname{mod}", "\\bmod": arith(boMod, args[0], args[1])
  of "\\Gamma":
    let x = fOf(args[0])
    let r = fgamma(x)
    if r != r:
      undefinedResult("\\Gamma(" & $numOf(args[0]) & "): \\Gamma has no value at 0 and at the " &
                      "negative integers")
    newFloat(r)
  of "\\operatorname{erf}": newFloat(ferf(fOf(args[0])))
  else:
    let r = statsBuiltin(name, args, handled)
    if handled: return r
    linalgBuiltin(name, args, base, handled)

proc evalBuiltin(name: string; args: seq[Value]): Value =
  case name
  of "\\sin":
    newFloat(fsin(args[0].toFloat))
  of "\\cos":
    newFloat(fcos(args[0].toFloat))
  of "\\tan": newFloat(ftan(args[0].toFloat))
  of "\\arctan":
    if args.len == 2: return newFloat(fatan2(args[0].toFloat, args[1].toFloat))
    newFloat(fatan(args[0].toFloat))
  of "\\sinh": newFloat(fsinh(args[0].toFloat))
  of "\\cosh": newFloat(fcosh(args[0].toFloat))
  of "\\tanh": newFloat(ftanh(args[0].toFloat))
  of "\\exp": newFloat(fexp(args[0].toFloat))
  else:
    cannotUse("the function " & name)

proc constantOf(name: string): Value =
  case name
  of "\\pi": newFloat(PI)
  of "\\infty": newFloat(Inf)
  of "\\varnothing": newNone()
  of "\\emptyset": newList(@[])
  of "\\top": newBool(true)
  of "\\bot": newBool(false)
  else: nil

proc howRun(name: string): string =
  "System " & name & " is run with two arguments: the starting values by name, then the times, " & name &
    "((TOKEN = VALUE, ..), (TIME, ..))."

proc nameValue(rt: Runtime; name: string; sc: Scope; styled: bool; style, inner: string): Value =
  let v = sc.lookup(name)
  if v != nil: return v
  if styled and style in ["small", "underparen", "underbrack", "overbrack", "underbrace"]:
    return rt.floatingSpots(inner, style, sc)
  if not styled and name.startsWith("idx") and name.len >= 3 and
     name[3 .. ^1].allCharsInSet({'0'..'9'}):
    return rt.floatingSpots(name, "small", sc)
  if rt.inDefinition and
     ((styled and style in ["small", "underparen", "underbrack", "overbrack", "underbrace"]) or
      (not styled and name.startsWith("idx"))):
    fail(name & " is a placeholder: it is a position in an access, LIST_{" & name &
         "}, in a brace or bold parentheses, and is not a value by itself.")
  if styled:
    if style == "mathbb" and inner in ["N", "W", "Z", "Q", "R"]:
      return Value(kind: vkNumSet, nsName: inner, nsMult: newInt(1))
    if style == "mathbb" and inner == "I":
      fail("\\mathbb{I} alone is the identity matrix of the size of what it multiplies: write it " &
           "in a product (\\mathbb{I} \\cdot A), or give its size, \\mathbb{I}_{n}.")
    if style == "mathrm" and inner == "i":
      fail("\\mathrm{i}, the imaginary unit, is not a real number.")
    if style == "mathrm" and inner == "e": return newFloat(E)
  if name in rt.systems: fail(howRun(name))
  fail("There is nothing by the name of: " & name)

proc pastEnd(what: string) {.noreturn.} =
  failUnreached(what & " is past the end of the list.")

proc notPosition(what: string; style = "small"): string =
  what & " is not a position: a position is a whole number from 1 (\\" & style & "{1} the first)."

proc noPosition(what: string) {.noreturn.} = fail(notPosition(what))

proc evalIndex(base, idx: Value): Value =
  case base.kind
  of vkGraph:
    fail("A graph has no plain positions: a position in a graph says which of its parts it " &
         "counts, a node (GRAPH_{\\underparen{2}}, its ends in the order its edges are " &
         "written), an edge (GRAPH_{\\underbrack{2}}) or a weight (GRAPH_{\\overbrack{2}}).")
  of vkList:
    let f = idx.toFloat
    if f != ffloor(f): noPosition($f)
    let k = idx.toInt
    if k < 1: noPosition($k)
    let at = int(k) - 1
    if at < base.items.len: return base.items[at]
    pastEnd("Position " & $k & " (of a list of " & $base.items.len & ")")
  else:
    failOutput("Position " & $idx & " of " & $base & ", a single value: it is not a list, so it " &
               "has no positions.")

const
  parTermsMin = 256
  parTermsBlock = 32
  parTermsRound = 65536

type
  TermSlot = object
    v: Value
    failed: bool
  TermCtx = object
    rt: Runtime
    body: Node
    alone: bool
    sc: Scope
    names: array[5, string]
    first: int64
    count: int
    blk: int
    slots: ptr UncheckedArray[TermSlot]
    firstFailed: Atomic[int]

proc termBody(ctx: pointer; b: int) {.nimcall, gcsafe.} =
  let t = cast[ptr TermCtx](ctx)
  {.cast(gcsafe).}:
    let rt = t.rt.forTask()
    let local = newScope(t.sc)
    for k in b * t.blk ..< min((b + 1) * t.blk, t.count):
      if k > t.firstFailed.load: return
      let iv = newInt(t.first + int64(k))
      for nm in t.names: local.define(nm, iv)
      try:
        t.slots[k] = TermSlot(v: rt.evalTerm(t.body, local, t.alone))
      except CatchableError, Defect:
        t.slots[k] = TermSlot(failed: true)
        lowerTo(t.firstFailed, k)
        return

# reporting only
var reportParallel* = false

proc parallelTerms(rt: Runtime; n, body: Node; sc, local: Scope; v: string; lower, upper: int64;
                   what: string; consume: proc (tv: Value)): bool =
  let least = if n.parFine: 1'i64 else: int64(parTermsMin)
  let alone = eachTermAlone(n)
  if exactDepth > 0: return false
  if not (n.parTerms and threadBudget > 1 and
          upper >= lower and (upper - lower >= least or upper - lower < 0)):
    return false
  var i = lower
  while true:
    let left = upper - i
    let cnt = if left >= int64(parTermsRound - 1) or left < 0: parTermsRound else: int(left) + 1
    var slots = newSeq[TermSlot](cnt)
    let blk = if n.parFine: 1 else: parTermsBlock
    var ctx = TermCtx(rt: rt, body: body, alone: alone, sc: sc, names: iterNames(v), first: i, count: cnt,
                      blk: blk, slots: cast[ptr UncheckedArray[TermSlot]](addr slots[0]))
    ctx.firstFailed.store(cnt)
    if reportParallel:
      stderr.writeLine "PARALLEL: " & what & " of " & $cnt & " terms on " & $threadBudget & " threads"
    parallelFor((cnt + blk - 1) div blk, termBody, addr ctx)
    checkMode()
    # errors match single-thread runs
    for k in 0 ..< cnt:
      var tv = slots[k].v
      if slots[k].failed or tv.isNil:
        let iv = newInt(i + int64(k))
        for nm in iterNames(v): local.define(nm, iv)
        tv = rt.evalTerm(body, local, alone)
      if not isNothing(tv): consume(tv)
    if int64(cnt) - 1 >= upper - i: break
    i += int64(cnt)
  true

type
  OperandCtx = object
    rt: Runtime
    nodes: ptr UncheckedArray[Node]
    sc: Scope
    slots: ptr UncheckedArray[TermSlot]

proc operandBody(ctx: pointer; k: int) {.nimcall, gcsafe.} =
  let t = cast[ptr OperandCtx](ctx)
  {.cast(gcsafe).}:
    let rt = t.rt.forTask()
    try:
      t.slots[k] = TermSlot(v: rt.eval(t.nodes[k], t.sc))
    except CatchableError, Defect:
      t.slots[k] = TermSlot(failed: true)

proc parallelValues*(rt: Runtime; nodes: seq[Node]; sc: Scope): seq[Value] =
  if threadBudget <= 1 or nodes.len < 2 or exactDepth > 0:
    for k in nodes: result.add rt.eval(k, sc)
    return
  var slots = newSeq[TermSlot](nodes.len)
  var ns = nodes
  var ctx = OperandCtx(rt: rt, nodes: cast[ptr UncheckedArray[Node]](addr ns[0]), sc: sc,
                       slots: cast[ptr UncheckedArray[TermSlot]](addr slots[0]))
  if reportParallel:
    stderr.writeLine "PARALLEL: " & $nodes.len & " operands on " & $threadBudget & " threads"
  parallelFor(nodes.len, operandBody, addr ctx)
  checkMode()
  for k in 0 ..< nodes.len:
    result.add(if slots[k].failed or slots[k].v.isNil: rt.eval(nodes[k], sc) else: slots[k].v)

proc operandValues*(rt: Runtime; n: Node; sc: Scope): seq[Value] =
  rt.parallelValues(n.kids, sc)

proc foldTerms(rt: Runtime; n: Node; sc: Scope; what: string;
               consume: proc (tv: Value)): tuple[lower, upper: int64] =
  let body = n.kids[^1]
  let lower = wholeBound(rt.eval(n.kids[0], sc), what)
  let upperNode = n.kids[1]
  if upperNode.isNil: noUpperBound(what)
  let upper = wholeBound(rt.eval(upperNode, sc), what)
  result = (lower, upper)
  let local = newScope(sc)
  if rt.parallelTerms(n, body, sc, local, n.iterVar, lower, upper, what, consume): return
  let alone = eachTermAlone(n)
  let names = iterNames(n.iterVar)
  var i = lower
  while i <= upper:
    let iv = newInt(i)
    for nm in names: local.define(nm, iv)
    let tv = rt.evalTerm(body, local, alone)
    if not isNothing(tv): consume(tv)
    if i == int64.high: break
    inc i

proc evalIterated(rt: Runtime; n: Node; sc: Scope): Value =
  var acc = newInt(if n.kind == nSum: 0 else: 1)
  let op = if n.kind == nSum: boAdd else: boMul
  discard rt.foldTerms(n, sc, (if n.kind == nSum: "\\sum" else: "\\prod"),
                       proc (tv: Value) = acc = arith(op, acc, tv))
  acc

proc writtenOf(n: Node): string
proc writtenBare(n: Node): string

proc evalBigLogic(rt: Runtime; n: Node; sc: Scope): Value =
  let what = case n.bigLop
             of loAnd: "\\bigwedge"
             of loOr: "\\bigvee"
             of loXor: "\\bigoplus"
  var acc = n.bigLop == loAnd
  discard rt.foldTerms(n, sc, what, proc (tv: Value) =
    let t = tv.toBool
    case n.bigLop
    of loAnd: acc = acc and t
    of loOr: acc = acc or t
    of loXor: acc = acc xor t)
  newBool(acc)

proc evalBigFold(rt: Runtime; n: Node; sc: Scope): Value =
  let what = foldName(n.foldOp)
  let opText = $n.foldOp
  var acc: Value = nil
  let (lower, upper) = rt.foldTerms(n, sc, what, proc (tv: Value) =
    acc = if acc.isNil: tv else: evalBin(n.foldOp, opText, acc, tv))
  if acc.isNil:
    let verb = case n.foldOp
               of boCup, boUplus: "join"
               of boCap, boSqcap: "intersect"
               else: "multiply"
    fail(what & "_{" & $lower & "}^{" & $upper & "} is over an empty range: it has nothing to " &
         verb & ".")
  acc

proc evalWhen(rt: Runtime; n: Node; sc: Scope): Value =
  let may = rt.maybeAt == n
  rt.maybeAt = nil
  let c = rt.eval(n.kids[0], sc)
  if c.isNil or c.kind != vkBool:
    failOutput(writtenOf(n) & ": its condition, " & writtenOf(n.kids[0]) & ", is " &
               (if c.isNil: "nothing" else: kindText(c)) & ", not true or false.")
  if not c.b:
    if may: return newNothing()
    let t = writtenOf(n)
    let sug = if n.inParens: t else: "(" & t & ")"
    failOutput(t & " comes to nothing (its condition is false), and here a value is " &
               "needed (in a list, a brace or a big operator's terms it would drop out): give it " &
               "one to fall back on, " & sug & " \\rightarrowtriangle W.")
  if may: return rt.evalMaybe(n.kids[1], sc)
  rt.eval(n.kids[1], sc)

proc evalFallback(rt: Runtime; n: Node; sc: Scope): Value =
  let may = rt.maybeAt == n
  rt.maybeAt = nil
  for k in n.kids:
    let v = rt.evalMaybe(k, sc)
    if not isNothing(v): return v
  if may: return newNothing()
  failOutput(writtenOf(n) & " comes to nothing (every alternative in it does), and here a value " &
             "is needed: end it with one that is always something, ... \\rightarrowtriangle W.")

type DerivOp = enum
  doPrime, doGrad, doDiv, doCurl, doLap

proc derivative(rt: Runtime; n: Node; sc: Scope; args: seq[Value]; op = doPrime;
                opText = ""; along: seq[string] = @[]): Value


proc hasPlaceholder(n: Node): bool

proc namesPlaceholder(n: Node): bool =
  if n.isNil: return false
  if n.kind == nAccess:
    for st in n.steps:
      if st.name.len > 0 or st.cons != nil: return true
      if namesPlaceholder(st.pos): return true
    for k in n.kids:
      if namesPlaceholder(k): return true
    return false
  if n.kind in {nStyled, nSym}: return hasPlaceholder(n)
  for k in n.kids:
    if namesPlaceholder(k): return true
  if n.kind == nBrace:
    for g in n.given:
      if namesPlaceholder(g): return true
  false

proc probability(rt: Runtime; n: Node; sc: Scope): Value =
  let name = n.fname
  let br = if n.kids.len == 1: n.kids[0] else: nil
  if br.isNil or br.kind != nBrace or not namesPlaceholder(br):
    fail(name & "(A) is the fraction of a list's positions where the statement A holds, A having a placeholder for " &
        "the position (\\Pr(LIST_{\\small{idx}} > 2)), and \\Pr((A) \\mid (B)) is that fraction among the positions " &
        "where B holds; " & writtenOf(if br != nil and br.slots.len > 0: br.slots[0] else: n) &
         " has no placeholder.")
  let rows = rt.eval(br, sc)
  let xs = if rows.isList: rows.items else: @[rows]
  if xs.len == 0:
    fail(name & ": " & (if br.given.len > 0: "the condition holds at no position"
                        else: "there is no position") & ", so the fraction is not defined.")
  var hits = 0
  for x in xs:
    if x.kind != vkBool:
      fail(name & "'s event is true or false at each position; at one it is " & kindText(x) & ".")
    if x.b: inc hits
  newFloat(roundQuotient(toBig(int64(hits)), toBig(int64(xs.len)), 0))

var usedLock: Lock
var usedWith: Table[string, seq[seq[Value]]]
initLock(usedLock)

proc noteUsed(name: string; args: seq[Value]) =
  withLock usedLock:
    usedWith.mgetOrPut(name, @[]).add args

proc wasUsedWith(rt: Runtime; name: string; n: Node; sc: Scope): Value =
  let fn = rt.funcOf(name)
  if fn.isNil:
    failOutput(name & " \\triangleright ..: " & name & " is not a function. F \\triangleright V is whether " &
         "the function F has been used with V as its argument.")
  let v = rt.eval(n.kids[0], sc)
  var want: seq[Value]
  if fn.params.len == 1: want = @[v]
  elif v.isList and v.items.len == fn.params.len: want = v.items
  else:
    failOutput(name & " takes " & $fn.params.len & " arguments: " & name & " \\triangleright (..) has " &
         "a list of that many.")
  var calls: seq[seq[Value]]
  withLock usedLock:
    calls = usedWith.getOrDefault(name)
  for c in calls:
    if c.len != want.len: continue
    var same = true
    for k in 0 ..< c.len:
      let e = rt.rel(roEq, c[k], want[k])
      if not (e.kind == vkBool and e.b):
        same = false
        break
    if same: return newBool(true)
  newBool(false)

const appliedTimes = "a function is applied a whole number of times from 0 (f^{\\circ 0}(x) is x)."

proc notACount(name, says, call, power: string): string =
  "a power written on " & name & "'s name is a count, a whole number from 1 up (" & name & "^{2}(x) is (" & name &
    "(x))^{2}); " & says & ". Write any other power as (" & call & ")^{" & power & "}."

proc rightCount(name: string; given: int) =
  let wrong = wrongCount(name, given)
  if wrong.len > 0: fail(wrong)

proc callWithValues(rt: Runtime; n: Node; name: string; args: seq[Value]; sc: Scope): Value =
  if n.times != nil:
    let tv = rt.eval(n.times, sc)
    let whole = writtenOf(n)
    proc noCount() {.noreturn.} =
      fail(whole & ": " & writtenOf(n.times) & " is " & $tv & ", which is not a number of times: " & appliedTimes)
    if not tv.isNumeric: noCount()
    let c = numOf(tv)
    var count: int
    if c.kind == vkInt and not c.isBig: count = int(c.i)
    elif c.kind == vkFloat and c.f == trunc(c.f) and abs(c.f) < 9.0e18: count = int(c.f)
    else: noCount()
    if count < 0: noCount()
    let fn = rt.funcOf(name)
    if fn == nil or fn.params.len != 1 or args.len != 1:
      fail(whole & ": f^{\\circ n} applies a function the program defines, of one input, n times.")
    let plain = Node(kind: nCall, fname: name)
    plain.kids = n.kids
    let ty = if fn.paramTypes.len > 0: fn.paramTypes[0] else: ""
    var v = settle(args[0], ty, "Parameter " & fn.params[0] & " of " & name, kindErr = true)
    for k in 1 .. count:
      v = rt.callWithValues(plain, name, @[v], sc)
    return v
  let power = if n.power != nil: rt.eval(n.power, sc) else: nil
  let base = if n.base != nil: rt.eval(n.base, sc) else: nil
  let fn = rt.funcOf(name)
  if fn != nil:
    if traceOn: traceRead("call", name)
    let local = newScope(rt.globals)
    for k, p in fn.params:
      if k < args.len:
        let ty = if k < fn.paramTypes.len: fn.paramTypes[k] else: ""
        local.define(p, settle(args[k], ty, "Parameter " & p & " of " & name, kindErr = true))
    if name in watchedFuncs:
      var given: seq[Value]
      for k, p in fn.params:
        if k < args.len: given.add local.lookup(p)
      noteUsed(name, given)
    var r: Value
    try:
      r = rt.withStmt(fn.body, local, proc (): Value = rt.eval(fn.body, local))
    except PastEndError as e:
      failOutput(e.msg)
    except KindError as e:
      fail(e.msg)
    return settle(r, fn.returnType, "The result of " & name)
  if name.len > 0 and name[^1] == '\'':
    return rt.derivative(n, sc, args)
  if name in ["\\operatorname{scan}", "\\operatorname{revscan}"]:
    return rt.scanBuiltin(name, args, power, base, sc, n)
  if name in ["\\operatorname{translate}"]:
    return rt.translateBuiltin(args, sc, n)
  if name in ["\\operatorname{eval}", "\\operatorname{evalrec}"]:
    return rt.evalBuiltin(name, args, sc, n)
  if name in ["\\operatorname{check}"]:
    return rt.checkBuiltin(args, sc, n)
  rightCount(name, args.len)
  block:
    var handled: bool
    let r = rt.distBuiltin(name, args, base, handled)
    if handled: return r
  if name == "\\chi":
    if power.isNil or not (power.kind == vkInt and not power.isBig and power.i == 2):
      fail("\\chi is written \\chi^{2}(O, E), the chi-squared statistic (or " &
           "\\operatorname{chisq}(O, E)).")
    var h: bool
    return statsBuiltin("\\operatorname{chisq}", args, h)
  let count = if name in builtinNames: power else: nil
  if count != nil:
    let c = numOf(count)
    let ok = (c.kind == vkInt and (c.isBig or c.i >= 1)) or
             (c.kind == vkFloat and c.f >= 1.0 and c.f == trunc(c.f))
    if not ok:
      let power = writtenOf(n.power)
      fail(writtenOf(n) & ": " & notACount(name, power & " is " & $count, name & "(..)", power))
  var handled: bool
  proc defined(r: Value): Value =
    if hasNaN(r):
      var parts: seq[string]
      for a in args: parts.add $a
      undefinedResult(name & "(" & parts.join(", ") & ")")
    r
  proc counted(r: Value): Value =
    if count.isNil: return r
    let c = numOf(count)
    if c.kind == vkFloat:
      let (m, e) = decompose(c.f)
      arith(boPow, r, mkInt(m shl e))
    else: arith(boPow, r, c)
  let r = evalPureBuiltin(name, args, base, handled)
  if handled: return counted(defined(r))
  for a in args:
    if a != nil and a.kind == vkNone: discard numOf(a)
  if base != nil and base.kind == vkNone: discard numOf(base)
  return counted(defined(evalBuiltin(name, args)))

include placeholders
include graphpaths
include types
include templates

proc inChoices*(rt: Runtime; n, choices: Node; sc: Scope): Value =
  var local = sc
  var left = n.kids[0]
  if not barePosition(left):
    local = newScope(sc)
    local.define("#left", rt.eval(left, sc))
    left = Node(kind: nSym, sym: "#left")
  proc holds(x: Node): bool =
    let u = unparen(x)
    if u != nil and not u.bracketed:
      if u.kind == nNot: return not holds(u.kids[0])
      if u.kind == nLogic:
        let (a, b) = (holds(u.kids[0]), holds(u.kids[1]))
        return case u.lop
               of loAnd: a and b
               of loOr: a or b
               of loXor: a != b
    rt.eval(Node(kind: nRel, rop: roIn, ropText: "\\in", inBrackets: n.inBrackets, held: n.held).withKids(left, x), local).toBool
  newBool(holds(choices) == (n.rop == roIn))

proc tokenIs(rt: Runtime; tok, s: Value): bool =
  if s.kind == vkBool: return rt.describedIn(tok, s) and not rt.describedIn(tok, newBool(not s.b))
  let c = rt.tctx(rt.globals)
  let p = pinnedValue(c, tok.tok)
  if not p.has or p.v.isNil: return false
  let v = relValue(c, tok.tok, p.v)
  if s.kind == vkToken:
    let q = pinnedValue(c, s.tok)
    if not q.has or q.v.isNil: return false
    return sameValue(v, relValue(c, s.tok, q.v))
  sameValue(v, unflag(s))
include limit
proc numericIntegral(rt: Runtime; n: Node; sc: Scope): Value
include quad
include quad_improper
include quad_multiple
include quad_numeric
include deriv
include systems
include syntax

proc callOverLists(rt: Runtime; name: string; n: Node; sc: Scope): Value =
  let shown = name & "\\llparenthesis .. \\rrparenthesis"
  var lists: seq[seq[Value]]
  for k, a in n.kids:
    let v = rt.eval(a, sc)
    if v.isList: lists.add v.items
    elif v.single: lists.add @[unflag(v)]
    else:
      failOutput(shown & ": its argument " & $(k + 1) & ", " & writtenOf(a) & ", is " &
                 kindText(v) & ", not a list. Every argument there is a list, one for each of " &
                 name & "'s parameters, and " & name & " is given their elements position by position.")
  let m = lists[0].len
  for k in 1 ..< lists.len:
    if lists[k].len != m:
      failOutput(shown & ": its lists are of different lengths (" & writtenOf(n.kids[0]) & " has " &
                 $m & " elements, " & writtenOf(n.kids[k]) & " " & $lists[k].len & "); their " &
                 "elements are given to " & name & " position by position.")
  proc argsAt(i: int): seq[Value] =
    for l in lists: result.add l[i]
  var res = newSeq[Value](m)
  var done = false
  if n.parOperands and threadBudget > 1 and m >= 2 and exactDepth == 0:
    if reportParallel:
      stderr.writeLine "PARALLEL: " & shown & " of " & $m & " elements on " & $threadBudget & " threads"
    let failed = parallelIndexed(m, proc (i: int) =
      res[i] = rt.forTask().callWithValues(n, name, argsAt(i), sc))
    for i in failed: res[i] = rt.callWithValues(n, name, argsAt(i), sc)
    done = true
  if not done:
    for i in 0 ..< m: res[i] = rt.callWithValues(n, name, argsAt(i), sc)
  newList(res)

proc callFunction(rt: Runtime; n: Node; sc: Scope): Value =
  let name = n.fname
  if name.startsWith(usedWithMark):
    return rt.wasUsedWith(name[usedWithMark.len .. ^1], n, sc)
  if name.startsWith(overListsMark):
    return rt.callOverLists(name[overListsMark.len .. ^1], n, sc)
  if name == "\\Pr":
    return rt.probability(n, sc)
  if name in rt.systems:
    if traceOn: traceRead("read", name)
    return rt.evalSystemCall(name, n, sc)
  if name == "\\operatorname{neighbors}":
    rightCount(name, n.kids.len)
    var nargs: seq[Value]
    for i, k in n.kids:
      nargs.add(if i == 1 and k != nil and k.kind == nNodeId: newNone() else: rt.eval(k, sc))
    return rt.neighborsOf(n, nargs, sc)
  var args = if n.parOperands: rt.operandValues(n, sc)
             else: newSeqOfCap[Value](n.kids.len)
  if args.len == 0:
    for a in n.kids: args.add rt.eval(a, sc)
  rt.callWithValues(n, name, args, sc)

proc identityFor(other: Value; left: bool): Value =
  if other.isListOfLists:
    let rows = rowsOf(other, "\\mathbb{I} times a matrix")
    return intIdentity(if left: rows.len else: rows[0].len)
  if other.isList: return intIdentity(other.items.len)
  fail("\\mathbb{I} without a size takes its size from the matrix or list it multiplies; here it " &
       "multiplies " & kindText(other) & ".")

include noderules

proc evalNode(rt: Runtime; n: Node; sc: Scope): Value =
  if n.isNil: return newNone()
  case n.kind
  of nNum:
    cgNum(n)
  of nSym: cgSym(rt, n, sc)
  of nStyled: cgStyled(rt, n, sc)
  of nStr:
    cgStr(n)
  of nBin:
    if n.bop == boMul:
      if isBareIdentity(n.kids[0]):
        let r = rt.eval(n.kids[1], sc)
        if n.beside: notBeside(r)
        return evalBin(boMul, n.bopText, identityFor(r, true), r)
      if isBareIdentity(n.kids[1]):
        let l = rt.eval(n.kids[0], sc)
        if n.beside: notBeside(l)
        return evalBin(boMul, n.bopText, l, identityFor(l, false))
    let l = rt.eval(n.kids[0], sc)
    let r = rt.eval(n.kids[1], sc)
    if n.beside:
      notBeside(l)
      notBeside(r)
    evalBin(n.bop, n.bopText, l, r)
  of nRel:
    if n.descJ != nil: return rt.describedAsIn(n, sc)
    let (ln, rn) = (n.kids[0], n.kids[1])
    if chained(n):
      var at = n
      var left = rt.eval(ln, sc)
      while true:
        let last = not chained(at)
        let right = rt.eval((if last: at.kids[1] else: at.kids[1].kids[0]), sc)
        let holds = if n.inBrackets: rt.relAsked(at.rop, left, right) else: rt.relBare(at.rop, left, right)
        if last or not holds.toBool: return holds
        left = right
        at = at.kids[1]
    if n.rop in {roIn, roNotIn}:
      let choices = unparen(rn)
      if choices != nil and choices.kind in {nLogic, nNot} and not choices.bracketed: return rt.inChoices(n, choices, sc)
      if barePosition(ln): return cgPositionIn(rt, n, rt.eval(ln, sc), rt.eval(rn, sc))
      var setSide = rn
      while setSide != nil and setSide.kind == nParens: setSide = setSide.kids[0]
      if setSide != nil and setSide.kind == nStr:
        if setSide.str == "Originator" and not setSide.isText:
          return cgInDescribedAs(rt, rt.eval(ln, sc), setSide.str, n.rop != roIn)
        if setSide.str in ["System", "system"] and not setSide.isText:
          return cgInSystem(rt, systemNameOf(ln), n.rop != roIn,
                            proc (): Value = rt.eval(ln, sc))
        return cgInType(rt, rt.eval(ln, sc), setSide.str, setSide.isText, n.rop != roIn, n.inBrackets, n.held)
    let l = rt.eval(ln, sc)
    let r = rt.eval(rn, sc)
    if n.held and n.rop in {roIn, roNotIn} and not (n.inBrackets and r.kind == vkGraph): return rt.rel(n.rop, l, r, held = true)
    if n.inBrackets: rt.relAsked(n.rop, l, r) else: rt.relBare(n.rop, l, r)
  of nLogic:
    let a = rt.eval(n.kids[0], sc)
    let b = rt.eval(n.kids[1], sc)
    let bt = b.toBool
    newBool(case n.lop
            of loAnd: a.toBool and bt
            of loOr: a.toBool or bt
            of loXor: a.toBool xor bt)
  of nNot: newBool(not rt.eval(n.kids[0], sc).toBool)
  of nNeg:
    let v = rt.eval(n.kids[0], sc)
    return negate(v)
  of nCall: rt.callFunction(n, sc)
  of nFrac:
    let nv = rt.eval(n.kids[0], sc)
    let dv = rt.eval(n.kids[1], sc)
    return evalBin(boDiv, "\\frac", nv, dv)
  of nSqrt:
    let v = rt.eval(n.kids[0], sc)
    return cgSqrt(v)
  of nRoot:
    return nthRoot(rt.eval(n.kids[0], sc), rt.eval(n.kids[1], sc))
  of nIndex:
    let base = listView(rt.eval(n.kids[0], sc))
    let idx = rt.eval(n.kids[1], sc)
    cgIndex(base, idx)
  of nSum, nProd:
    rt.evalIterated(n, sc)
  of nBigLogic: rt.evalBigLogic(n, sc)
  of nAbs:
    let v = rt.eval(n.kids[0], sc)
    return cgAbs(v)
  of nFloor, nCeil, nRound:
    return roundingOf(n.kind, rt.eval(n.kids[0], sc), n.asInt)
  of nFact:
    return factorialOf(rt.eval(n.kids[0], sc))
  of nBinom:
    return binomialOf(rt.eval(n.kids[0], sc), rt.eval(n.kids[1], sc))
  of nCases:
    for p in 0 ..< n.kids.len div 2:
      if rt.eval(n.kids[2 * p + 1], sc).toBool: return rt.eval(n.kids[2 * p], sc)
    rt.eval(n.kids[^1], sc)
  of nTuple:
    if n.inPlaceTemplate: return rt.inPlaceTemplate(n, sc)
    var xs = newSeqOfCap[Value](n.kids.len)
    for e in n.kids:
      let v = rt.evalMaybe(e, sc)
      if not isNothing(v): xs.add v
    newList(xs)
  of nParens: rt.eval(n.kids[0], sc)
  of nCard:
    let o = cgCardOverride(n, sc)
    if o != nil: return o
    cgCard(rt.eval(n.kids[0], sc))
  of nCharLen: rt.charLen(n, sc)
  of nAccess: rt.evalAccess(n, sc)
  of nBrace: rt.evalBrace(n, sc)
  of nBold: rt.evalBold(n, sc)
  of nGraphSet: rt.evalGraphSet(n, sc)
  of nLimit:
    rt.evalLimit(n, sc)
  of nIntegral:
    rt.evalIntegral(n, sc)
  of nPath: rt.evalPath(n, sc)
  of nWhen: rt.evalWhen(n, sc)
  of nFallback: rt.evalFallback(n, sc)
  of nNabla: rt.evalNabla(n, sc)
  of nMatrix:
    var rows = newSeqOfCap[seq[Value]](n.rowLens.len)
    var k = 0
    for len in n.rowLens:
      var row = newSeqOfCap[Value](len)
      for _ in 0 ..< len:
        row.add rt.eval(n.kids[k], sc)
        inc k
      rows.add row
    matrixOfRows(rows)
  of nIdentity:
    let nv = rt.eval(n.kids[0], sc)
    return identityMatrix(nv)
  of nNorm:
    let v = rt.eval(n.kids[0], sc)
    let o = n.kids[1]
    let label = if o != nil and o.kind == nStyled and o.style == "mathrm": o.sname
                else: ""
    return cgNorm(v, label, (if o != nil and label.len == 0: rt.eval(o, sc) else: nil))
  of nInner:
    cgInnerCount(n)
    let a = rt.eval(n.kids[0], sc)
    let b = rt.eval(n.kids[1], sc)
    cgInner(a, b)
  of nTranspose:
    let v = rt.eval(n.kids[0], sc)
    transposeOf(v)
  of nBigFold: rt.evalBigFold(n, sc)
  of nEdge, nNodeId, nUnsupported: cgUnsupported(n)
  of nMerge:
    fail(mergeOutside(writtenOf(n)))
  of nTypedAs: rt.evalTypedAs(n, sc)

proc evalTypedAs*(rt: Runtime; n: Node; sc: Scope): Value =
  for i, nm in n.taNames:
    let v = sc.lookup(nm)
    if v.isNil:
      fail(writtenOf(n) & ": " & nm & " is not a name of the description's header, so it has " &
           "no value to read as " & typeText(n.taTypes[i]) & ".")
    if n.taTypes[i] == tokenRole:
      if v.kind != vkToken: return newBool(false)
    elif not inTypeName(v, n.taTypes[i]): return newBool(false)
  rt.eval(n.kids[0], sc)

proc eval*(rt: Runtime; n: Node; sc: Scope): Value =
  if n != nil and n.code != nil: return cast[NodeCode](n.code)(rt, n, sc)
  if compiledMode:
    if n.isNil: return newNone()
    if reportCodeless and n.kind notin {nNum, nSym, nStyled, nStr}:
      stderr.writeLine "CODELESS: " & $n.kind & " " & exprText(n)
    return cgPost(n, rt.evalNode(n, sc))
  result = rt.evalNode(n, sc)
  if n != nil: result = cgPost(n, result)
