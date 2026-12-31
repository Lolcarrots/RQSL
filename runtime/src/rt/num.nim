import std/[math, strutils, tables]
import values, bignum, fmath, ir

const truthNumber* = "\\mathds{I}(S) is 1 where the statement S holds, and 0 where it does not"

const normTakes* = "\\lVert .. \\rVert is the norm of a list, and what is in it here is "
const normList* = ": a number's " &
  "absolute value is \\left| .. \\right|, and a list of one value is written \\lbrace -7 \\rbrace or is a name " &
  "declared list (parentheses around one value make no list)."
const absTakes* = "\\left| .. \\right| is the absolute value of a number, and what is in it here is a list: a " &
                   "list's norm is \\lVert .. \\rVert, and a matrix's determinant is \\det(..)."

proc numOf*(v: Value): Value =
  case v.kind
  of vkInt, vkFloat: v
  of vkNone:
    fail("none is not a number, so it cannot be used in arithmetic (none is the value of " &
         "\\varnothing and of a place left empty in \\lbrace .. \\rbrace).")
  of vkBool: failKind("Cannot use a truth value as a number: " & truthNumber)
  else: failKind("Cannot use " & v.oldKindName & " as a number")

proc undefinedResult*(what: string) {.noreturn.} =
  fail("The result is not defined: " & what & ".")

proc hasNaN*(v: Value): bool =
  if v.isNil: return false
  case v.kind
  of vkFloat: v.f != v.f
  of vkList:
    for it in v.items:
      if hasNaN(it): return true
    false
  else: false

const maxIntBits* = 1 shl 20

proc bigOf*(v: Value): BigInt =
  if v.isBig: v.big else: toBig(v.i)

proc mkInt*(b: BigInt): Value =
  if b.fitsInt64: newInt(b.toInt64) else: Value(kind: vkInt, isBig: true, big: b)

proc checkBits(bits: int; what: string) =
  if bits > maxIntBits:
    fail("The exact result of " & what & " would have more than " & $maxIntBits &
         " bits, more than an integer may have.")

proc fOf*(v: Value): float64 =
  let v = numOf(v)
  if v.kind == vkInt: (if v.isBig: toFloat(v.big) else: intToFloat(v.i)) else: v.f

proc intRepr(v: Value): string = (if v.isBig: $v.big else: $v.i)

proc notReal*(what: string) {.noreturn.} =
  fail(what & " is not a real number.")

proc isWholeF(x: float64): bool = x == x and abs(x) != Inf and x == trunc(x)

proc powFF(x, y: float64): float64 =
  if x < 0.0 and y == y and abs(y) != Inf and not isWholeF(y):
    notReal("(" & fmtFloat(x) & ")^{" & fmtFloat(y) & "}")
  fpow(x, y)

proc powFI(x: float64; e: int64): float64 =
  if e >= -9007199254740992'i64 and e <= 9007199254740992'i64:
    return fpow(x, float64(e))
  let m = fpow(abs(x), intToFloat(e))
  if signbit(x) and (e and 1) != 0: -m else: m

proc oddInt(v: Value): bool =
  if v.isBig: not floorDivMod(v.big, toBig(2)).r.isZero else: (v.i and 1) != 0

proc remainderBy0() {.noreturn.} = fail("Division by zero is not defined: the remainder of a division by 0.")

proc intOp(op: BinOp; a, b: Value): Value =
  let small = not a.isBig and not b.isBig
  case op
  of boAdd:
    if small:
      let r = addII(a.i, b.i)
      if r.isInt: return newInt(r.i)
    mkInt(bigOf(a) + bigOf(b))
  of boSub:
    if small:
      let r = subII(a.i, b.i)
      if r.isInt: return newInt(r.i)
    mkInt(bigOf(a) - bigOf(b))
  of boMul:
    if small:
      let r = mulII(a.i, b.i)
      if r.isInt: return newInt(r.i)
    let (x, y) = (bigOf(a), bigOf(b))
    checkBits(x.bitLen + y.bitLen - 1, "a product")
    mkInt(x * y)
  of boDiv:
    if small: return newFloat(divII(a.i, b.i))
    if not b.isBig and b.i == 0:
      return newFloat(if a.big.isNeg: NegInf else: Inf)
    newFloat(roundQuotient(bigOf(a), bigOf(b), 0))
  of boMod:
    if not b.isBig and b.i == 0: remainderBy0()
    if small: return newInt(floorModII(a.i, b.i))
    mkInt(floorDivMod(bigOf(a), bigOf(b)).r)
  of boPow:
    let base = bigOf(a)
    if b.isBig or b.i < 0:
      let negExp = if b.isBig: b.big.isNeg else: b.i < 0
      if not a.isBig and a.i in [-1'i64, 0, 1]:
        let r = if a.i == 0: (if negExp: Inf else: 0.0)
                elif a.i == 1: 1.0
                elif oddInt(b): -1.0
                else: 1.0
        return (if negExp: newFloat(r) else: newInt(int64(r)))
      if not negExp: checkBits(maxIntBits + 1, "a power")
      if not b.isBig and not a.isBig:
        return newFloat(powII(a.i, b.i).f)
      let huge = b.isBig or b.i == int64.low
      let e = if huge: -1'i64 else: -b.i
      let neg = base.isNeg and oddInt(b)
      if huge or e > 1200 or (base.bitLen - 1) * int(e) > 1200:
        return newFloat(if neg: -0.0 else: 0.0)
      return newFloat(roundQuotient(toBig(1), pow(base, int(e)), 0))
    if small:
      let r = powII(a.i, b.i)
      if r.isInt: return newInt(r.i)
    let e = b.i
    if base.bitLen <= 1 or base.isZero:
      return mkInt(pow(base, int(min(e, 2))))
    if float64(base.bitLen - 1) * float64(e) >= float64(maxIntBits): checkBits(maxIntBits + 1, "a power")
    let r = pow(base, int(e))
    checkBits(r.bitLen, "a power")
    mkInt(r)
  of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: intOp(boMul, a, b)

proc dyadic(v: Value): tuple[m: BigInt, e: int] =
  if v.kind == vkInt: (bigOf(v), 0) else: decompose(v.f)

proc bigFloatOp(op: BinOp; a, b: Value): Value =
  let fl = if a.kind == vkFloat: a.f else: b.f
  let big = if a.kind == vkInt: a else: b
  if op == boPow:
    if a.kind == vkInt: return newFloat(powFF(toFloat(a.big), b.f))
    let m = fpow(abs(a.f), toFloat(b.big))
    return newFloat(if signbit(a.f) and oddInt(b): -m else: m)
  if fl != fl or abs(fl) == Inf or (fl == 0.0 and op in {boMul, boDiv}):
    let proxy = if big.big.isNeg: -1.0 else: 1.0
    let (x, y) = if a.kind == vkFloat: (a.f, proxy) else: (proxy, b.f)
    case op
    of boAdd: return newFloat(x + y)
    of boSub: return newFloat(x - y)
    of boMul: return newFloat(x * y)
    of boDiv: return newFloat(x / y)
    of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: return newFloat(x * y)
    of boMod:
      if y == 0.0: remainderBy0()
      if x != x or y != y or abs(x) == Inf: return newFloat(NaN)
      let xv = if a.kind == vkFloat: a.f else: toFloat(a.big)
      if xv == 0.0 or (xv < 0.0) == (y < 0.0): return newFloat(xv)
      return newFloat(y)
    of boPow: discard
  let (ma, ea) = dyadic(a)
  let (mb, eb) = dyadic(b)
  case op
  of boAdd, boSub:
    let e = min(ea, eb)
    let x = ma shl (ea - e)
    let y = mb shl (eb - e)
    newFloat(toFloatScaled(if op == boAdd: x + y else: x - y, e))
  of boMul: newFloat(toFloatScaled(ma * mb, ea + eb))
  of boDiv: newFloat(roundQuotient(ma, mb, ea - eb))
  of boMod:
    if mb.isZero: remainderBy0()
    let e = min(ea, eb)
    let r = floorDivMod(ma shl (ea - e), mb shl (eb - e)).r
    if r.isZero:
      let bneg = if b.kind == vkFloat: signbit(b.f) else: b.big.isNeg
      return newFloat(if bneg: -0.0 else: 0.0)
    newFloat(toFloatScaled(r, e))
  of boPow: newFloat(NaN)
  of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: newFloat(toFloatScaled(ma * mb, ea + eb))

proc isZeroNum(v: Value): bool =
  if v.kind == vkInt: not v.isBig and v.i == 0 else: v.f == 0.0

proc isNegNum(v: Value): bool =
  if v.kind == vkInt: (if v.isBig: v.big.isNeg else: v.i < 0) else: v.f < 0.0

proc divisionByZero*(what: string) {.noreturn.} =
  fail("Division by zero is not defined: " & what & ".")

proc arithRaw(op: BinOp; a, b: Value): Value =
  if op in {boCup, boCap, boUplus, boSetminus, boSqcap}:
    fail("A fault in rqsl, not in the program: the set operator " & $op & " in arithmetic")
  if b != nil and b.kind == vkNone: discard numOf(b)
  let a = numOf(a)
  let b = numOf(b)
  if op == boDiv and isZeroNum(b):
    divisionByZero($a & " divided by " & $b)
  if op == boPow and isZeroNum(a) and isNegNum(b):
    divisionByZero($a & " to the power " & $b & " divides by " & $a)
  if op == boPow:
    let infA = a.kind == vkFloat and abs(a.f) == Inf
    let infB = b.kind == vkFloat and abs(b.f) == Inf
    if (infA and isZeroNum(b)) or
       (infB and ((a.kind == vkInt and not a.isBig and abs(a.i) == 1) or
                  (a.kind == vkFloat and abs(a.f) == 1.0))):
      undefinedResult($a & " to the power " & $b)
  if op in {boOdot, boOtimes, boBoxdot}: return arithRaw(boMul, a, b)
  if op == boCross:
    fail("The cross product (\\bold{\\times}) is of two 3-vectors; " & $a & " and " & $b &
         " are numbers.")
  if a.kind == vkInt and b.kind == vkInt: return intOp(op, a, b)
  if (a.kind == vkInt and a.isBig) or (b.kind == vkInt and b.isBig):
    return bigFloatOp(op, a, b)
  if a.kind == vkInt:
    let (i, y) = (a.i, b.f)
    case op
    of boAdd: newFloat(addIF(i, y))
    of boSub: newFloat(subIF(i, y))
    of boMul: newFloat(mulIF(i, y))
    of boDiv: newFloat(divIF(i, y))
    of boPow: newFloat(powFF(intToFloat(i), y))
    of boMod:
      if y == 0.0: remainderBy0()
      newFloat(floorModIF(i, y))
    of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: newFloat(mulIF(i, y))
  elif b.kind == vkInt:
    let (x, j) = (a.f, b.i)
    case op
    of boAdd: newFloat(addIF(j, x))
    of boSub: newFloat(subFI(x, j))
    of boMul: newFloat(mulIF(j, x))
    of boDiv: newFloat(divFI(x, j))
    of boPow: newFloat(powFI(x, j))
    of boMod:
      if j == 0: remainderBy0()
      newFloat(floorModFI(x, j))
    of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: newFloat(mulIF(j, x))
  else:
    let (x, y) = (a.f, b.f)
    case op
    of boAdd: newFloat(x + y)
    of boSub: newFloat(x - y)
    of boMul: newFloat(x * y)
    of boDiv: newFloat(x / y)
    of boPow: newFloat(powFF(x, y))
    of boMod:
      if y == 0.0: remainderBy0()
      newFloat(floorModFF(x, y))
    of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: newFloat(x * y)

proc arith*(op: BinOp; a, b: Value): Value =
  result = arithRaw(op, a, b)
  if result.kind == vkFloat and result.f != result.f:
    let word = case op
               of boAdd: " plus "
               of boSub: " minus "
               of boMul: " times "
               of boDiv: " divided by "
               of boPow: " to the power "
               of boMod: " modulo "
               of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap: " times "
    undefinedResult($numOf(a) & word & $numOf(b))

proc negate*(v: Value): Value =
  let v = numOf(v)
  if v.kind == vkFloat: return newFloat(-v.f)
  if not v.isBig and v.i != int64.low: return newInt(-v.i)
  mkInt(-bigOf(v))

proc absolute*(v: Value): Value =
  let v = numOf(v)
  if v.kind == vkFloat: return newFloat(abs(v.f))
  if not v.isBig and v.i != int64.low: return newInt(abs(v.i))
  mkInt(abs(bigOf(v)))

proc cmpNum*(a, b: Value): int =
  let a = numOf(a)
  let b = numOf(b)
  if a.kind == vkInt and b.kind == vkInt:
    if not a.isBig and not b.isBig: return cmp(a.i, b.i)
    return cmp(bigOf(a), bigOf(b))
  if (a.kind == vkInt and a.isBig) or (b.kind == vkInt and b.isBig):
    let f = if a.kind == vkFloat: a.f else: b.f
    if f != f: return 2
    let c = if abs(f) == Inf:
              (if a.kind == vkFloat: (if f > 0: 1 else: -1) else: (if f > 0: -1 else: 1))
            else:
              let (ma, ea) = dyadic(a)
              let (mb, eb) = dyadic(b)
              let e = min(ea, eb)
              cmp(ma shl (ea - e), mb shl (eb - e))
    return c
  if a.kind == vkInt: return cmpIF(a.i, b.f)
  if b.kind == vkInt:
    let c = cmpIF(b.i, a.f)
    return (if c == 2: 2 else: -c)
  if a.f != a.f or b.f != b.f: 2
  elif a.f < b.f: -1
  elif a.f > b.f: 1
  else: 0

proc noUpperBound*(op: string) {.noreturn.} =
  fail(op & " has no upper bound: write it, as in _{i=1}^{3}, or as ^{\\#(LIST)} to go to the end of a list.")

proc wholeBound*(v: Value; what: string): int64 =
  let v = numOf(v)
  if v.kind == vkInt:
    if v.isBig: fail(what & ": the bound " & $v & " is too large to count to.")
    return v.i
  if v.f != v.f or abs(v.f) == Inf:
    fail(what & " needs finite bounds; got " & fmtFloat(v.f) & ".")
  if v.f != floor(v.f):
    fail(what & ": the bound " & fmtFloat(v.f) & " is not a whole number, and its variable counts whole " &
         "numbers from its lower bound to its upper one (\\lfloor x \\rfloor or \\lceil x \\rceil makes a bound whole).")
  if v.f >= 9223372036854775808.0 or v.f < -9223372036854775808.0:
    fail(what & ": the bound " & fmtFloat(v.f) & " is outside the 64-bit integer range.")
  int64(v.f)

proc sameValue*(a, b: Value): bool

proc sameEdges(a, b: Value): bool =
  if a == b: return true
  if a.edges.len != b.edges.len: return false
  var spots = initTable[string, seq[int]]()
  proc key(e: GEdge): string =
    if e.relOp == "\\leftrightarrow" and e.tgt < e.src: e.tgt & "\x1e" & e.src & "\x1e" & e.relOp
    else: e.src & "\x1e" & e.tgt & "\x1e" & e.relOp
  for i, e in b.edges: spots.mgetOrPut(key(e), @[]).add i
  for e in a.edges:
    let k = key(e)
    if k notin spots: return false
    var at = -1
    for i, x in spots[k]:
      let w = b.edges[x].weight
      if at < 0 and (if w.isNil or e.weight.isNil: w == e.weight else: sameValue(w, e.weight)): at = i
    if at < 0: return false
    spots[k].delete(at)
  true

proc sameValue*(a, b: Value): bool =
  if a.isNumeric and b.isNumeric: return cmpNum(a, b) == 0
  if a.kind != b.kind: return false
  case a.kind
  of vkList:
    if a.items.len != b.items.len: return false
    for k in 0 ..< a.items.len:
      if not sameValue(a.items[k], b.items[k]): return false
    true
  of vkStr: a.s == b.s
  of vkBool: a.b == b.b
  of vkNone: true
  of vkType: a.typeName == b.typeName
  of vkToken: a.tok == b.tok
  of vkGraph: sameEdges(a, b)
  of vkDist:
    if a.dname != b.dname or a.dparams.len != b.dparams.len: return false
    for k in 0 ..< a.dparams.len:
      if not sameValue(a.dparams[k], b.dparams[k]): return false
    true
  of vkNumSet: a.nsName == b.nsName and sameValue(a.nsMult, b.nsMult)
  else: false

proc numKey*(v: Value): string =
  let v = numOf(v)
  if v.kind == vkInt: return intRepr(v)
  let f = v.f
  if f != f: return "nan"
  if f == Inf: return "+inf"
  if f == NegInf: return "-inf"
  if f == trunc(f) and abs(f) < 9.0e18: return $int64(f)
  let (m, e) = decompose(f)
  if m.isZero: return "0"
  if e >= 0: return $(m shl e)
  $m & "p" & $e

proc kindText*(v: Value): string =
  case v.kind
  of vkInt: "the int " & $v
  of vkFloat: "the f64 " & fmtFloat(v.f)
  of vkList: (if v.isTemplate: "a template" elif v.isMatrix: "a matrix" else: "a list")
  of vkStr: "a string"
  of vkBool: "a truth value"
  of vkNone: "none"
  of vkGraph: "a graph"
  of vkNumSet: "a number set"
  of vkToken: "a token"
  of vkType: "a type"
  of vkDist: "the distribution " & $v

proc declaredHint*(label: string; isF64, isList: bool): string =
  if label == "int" and isF64:
    ". An int takes no f64, not even a whole one: \\bold{\\lfloor} ... \\bold{\\rfloor}, " &
      "\\bold{\\lceil} ... \\bold{\\rceil} or \\bold{\\lfloor} ... \\bold{\\rceil} make an int"
  elif label in ["int", "f64"] and isList:
    ", not a single number: a list is declared list"
  elif label == "list" and not isList:
    ", not a list (a single value is a list when it is written as one: (x))"
  else: ""

proc settle*(v: Value; label, what: string; kindErr = false): Value =
  if v != nil and v.single:
    if label == "list": return newList(@[v])
    return settle(unflag(v), label, what, kindErr)
  proc wrong(): Value =
    let why = if v != nil and v.kind == vkNone:
                " (none is the value of \\varnothing and of a place left empty in \\lbrace .. \\rbrace)"
              else: declaredHint(label, v != nil and v.kind == vkFloat, v != nil and v.isList)
    let msg = what & " is declared " & label & ", but its value is " & kindText(v) & why & "."
    if kindErr and not (v != nil and v.kind == vkNone): failKind(msg) else: fail(msg)
  case label
  of "int":
    (if v.kind == vkInt: v else: wrong())
  of "f64":
    if v.kind == vkFloat: v
    elif v.kind == vkInt: newFloat(fOf(v))
    else: wrong()
  of "list":
    (if v.isList: v else: wrong())
  of "string": (if v.kind == vkStr: v else: wrong())
  of "bool": (if v.kind == vkBool: v else: wrong())
  of "graph":
    (if v.kind == vkGraph: v else: wrong())
  of "dist": (if v.kind == vkDist: v else: wrong())
  else: v

proc wholeOf*(v: Value; what: string): int64 =
  let v = numOf(v)
  if v.kind == vkInt:
    if v.isBig: fail(what & " needs a whole number that fits in 64 bits; got " & $v.big & ".")
    return v.i
  let f = v.f
  if not isWholeF(f): fail(what & " needs a whole number; got " & fmtFloat(f) & ".")
  if f >= 9223372036854775808.0 or f < -9223372036854775808.0:
    fail(what & " needs a whole number that fits in 64 bits; got " & fmtFloat(f) & ".")
  int64(f)

proc rangeProduct(lo, hi: int64): BigInt =
  if lo > hi: return toBig(1)
  if hi - lo < 8:
    result = toBig(lo)
    for k in lo + 1 .. hi: result = result * toBig(k)
    return
  let mid = lo + (hi - lo) div 2
  let x = rangeProduct(lo, mid)
  let y = rangeProduct(mid + 1, hi)
  checkBits(x.bitLen + y.bitLen - 1, "a factorial")
  x * y

proc exactWhole(v: Value; what: string): BigInt =
  let v = numOf(v)
  if v.kind == vkInt: return bigOf(v)
  let f = v.f
  if not isWholeF(f): fail(what & " needs a whole number; got " & fmtFloat(f) & ".")
  if f >= 9223372036854775808.0 or f < -9223372036854775808.0:
    let (m, e) = decompose(f)
    return m shl e
  toBig(int64(f))

proc factorialOf*(v: Value): Value =
  let nb = exactWhole(v, "A factorial")
  if nb.isNeg: fail("A factorial needs a whole number >= 0; got " & $nb & ".")
  if not nb.fitsInt64: checkBits(maxIntBits + 1, "a factorial")
  let n = nb.toInt64
  if n <= 20: return newInt(factorialN(n).i)
  if float64(n) * flog2(float64(n) / E) > float64(maxIntBits): checkBits(maxIntBits + 1, "a factorial")
  let r = rangeProduct(2, n)
  checkBits(r.bitLen, "a factorial")
  mkInt(r)

proc binomialOf*(nv, kv: Value): Value =
  let n = exactWhole(nv, "A binomial coefficient")
  let k = exactWhole(kv, "A binomial coefficient")
  if k.isNeg: return newInt(0)
  var bigN: BigInt
  var neg = false
  if not n.isNeg:
    if cmp(k, n) > 0: return newInt(0)
    bigN = n
  else:
    bigN = k - n - toBig(1)
    neg = not floorDivMod(k, toBig(2)).r.isZero
  let other = bigN - k
  let mb = if cmp(other, k) < 0: other else: k
  if mb.isZero: return newInt(if neg: -1 else: 1)
  if not mb.fitsInt64 or mb.toInt64 > maxIntBits: checkBits(maxIntBits + 1, "a binomial coefficient")
  let m = mb.toInt64
  let fm = float64(m)
  var lb = fm * (float64(bigN.bitLen - 1) - flog2(fm))
  if bigN.bitLen <= 1000:
    let nf = toFloat(bigN)
    let p = fm / nf
    let h = -(p * flog2(p) + (1.0 - p) * flog2(1.0 - p))
    lb = max(lb, nf * h - flog2(nf + 1.0))
  if lb > float64(maxIntBits) * 1.01 + 64.0: checkBits(maxIntBits + 1, "a binomial coefficient")
  var c = toBig(1)
  for i in 0'i64 ..< m:
    c = divmod(c * (bigN - toBig(i)), toBig(i + 1)).q
    checkBits(c.bitLen, "a binomial coefficient")
  mkInt(if neg: -c else: c)

proc roundingOf*(kind: NodeKind; v: Value; asInt: bool): Value =
  let v = numOf(v)
  if v.kind == vkInt: return v
  let f = case kind
          of nFloor: ffloor(v.f)
          of nCeil: fceil(v.f)
          else: fround(v.f)
  if not asInt: return newFloat(f)
  let what = case kind
             of nFloor: "\\bold{\\lfloor}..\\bold{\\rfloor}"
             of nCeil: "\\bold{\\lceil}..\\bold{\\rceil}"
             else: "\\bold{\\lfloor}..\\bold{\\rceil}"
  if f != f or abs(f) == Inf:
    fail(what & " of " & fmtFloat(v.f) & " has no whole-number value.")
  if f >= 9223372036854775808.0 or f < -9223372036854775808.0:
    let (m, e) = decompose(f)
    return mkInt(m shl e)
  newInt(int64(f))

proc nextUp(x: float64): float64 = cast[float64](cast[uint64](x) + 1)
proc nextDown(x: float64): float64 = cast[float64](cast[uint64](x) - 1)

proc midpoint(a, b: float64): tuple[m: BigInt, e: int] =
  let (ma, ea) = decompose(a)
  let (mb, eb) = decompose(b)
  let e = min(ea, eb)
  ((ma shl (ea - e)) + (mb shl (eb - e)), e - 1)

proc cmpPow(m: BigInt; e, n: int; x: float64): int =
  let (mx, ex) = decompose(x)
  let lhs = pow(m, n)
  let le = e * n
  if le >= ex: cmp(lhs shl (le - ex), mx) else: cmp(lhs, mx shl (ex - le))

proc oddMantissa(y: float64): bool = (cast[uint64](y) and 1'u64) == 1'u64

proc rootPositive(x: float64; n: int): float64 =
  if n == 2: return fsqrt(x)
  var y = fpow(x, 1.0 / float64(n))
  let yn1 = fpow(y, float64(n - 1))
  if yn1 > 0.0 and yn1 != Inf:
    let z = (float64(n - 1) * y + x / yn1) / float64(n)
    if z > 0.0 and z != Inf: y = z
  while true:
    let up = nextUp(y)
    if up != Inf:
      let (mu, eu) = midpoint(y, up)
      let c = cmpPow(mu, eu, n, x)
      if c < 0 or (c == 0 and y.oddMantissa):
        y = up
        continue
    let dn = nextDown(y)
    if dn > 0.0:
      let (md, ed) = midpoint(dn, y)
      let c = cmpPow(md, ed, n, x)
      if c > 0 or (c == 0 and y.oddMantissa):
        y = dn
        continue
    return y

proc nthRoot*(nv, xv: Value): Value =
  let nn = numOf(nv)
  let x = fOf(xv)
  let nf = fOf(nn)
  if nf == 0.0: fail("\\sqrt[0]{..} is not defined.")
  if x == 0.0 and nf < 0.0:
    divisionByZero("\\sqrt[" & $nn & "]{0} is 0 to the power 1/(" & $nn & "), which divides by 0")
  if (nn.kind == vkInt and not nn.isBig) or (nn.kind == vkFloat and isWholeF(nf) and abs(nf) < 9.2e18):
    let n = if nn.kind == vkInt: nn.i else: int64(nf)
    if n >= 1 and n <= 1024:
      if n == 1 or x != x or x == 0.0 or abs(x) == Inf:
        if x < 0.0 and n mod 2 == 0: notReal("\\sqrt[" & $n & "]{" & fmtFloat(x) & "}")
        if n == 1 or x != x or x == 0.0: return newFloat(x)
        return newFloat(if x > 0.0: Inf elif n mod 2 == 1: -Inf else: NaN)
      if x < 0.0:
        if n mod 2 == 0: notReal("\\sqrt[" & $n & "]{" & fmtFloat(x) & "}")
        return newFloat(-rootPositive(-x, int(n)))
      return newFloat(rootPositive(x, int(n)))
    if x < 0.0:
      if n mod 2 == 0: notReal("\\sqrt[" & $n & "]{" & fmtFloat(x) & "}")
      return newFloat(-fpow(-x, 1.0 / nf))
    return newFloat(fpow(x, 1.0 / nf))
  if nn.kind == vkInt or isWholeF(nf):
    let odd = if nn.kind == vkInt: oddInt(nn) else: false
    if x < 0.0:
      if not odd: notReal("\\sqrt[" & (if nn.kind == vkInt: intRepr(nn) else: fmtFloat(nf)) & "]{" & fmtFloat(x) & "}")
      return newFloat(-fpow(-x, 1.0 / nf))
    return newFloat(fpow(x, 1.0 / nf))
  if x < 0.0: notReal("\\sqrt[" & fmtFloat(nf) & "]{" & fmtFloat(x) & "}")
  newFloat(fpow(x, 1.0 / nf))

proc textNumber*(t: string): Value =
  var i = 0
  let neg = t.len > 0 and t[0] == '-'
  if neg: inc i
  let d0 = i
  while i < t.len and t[i] in {'0'..'9'}: inc i
  if i == d0: return nil
  if i == t.len:
    let body = t[d0 ..< t.len]
    var mag: Value
    try: mag = newInt(parseBiggestInt(body))
    except ValueError: mag = mkInt(parseBigInt(body))
    if not neg: return mag
    if mag.kind == vkInt and not mag.isBig: return newInt(-mag.i)
    return mkInt(-bigOf(mag))
  if t[i] != '.': return nil
  inc i
  let f0 = i
  while i < t.len and t[i] in {'0'..'9'}: inc i
  if i == f0 or i != t.len: return nil
  try: newFloat(parseFloat(t))
  except ValueError: nil

proc textValue*(t: string): Value =
  result = textNumber(t)
  if result != nil: return
  result = case t
           of "inf", "\\infty": newFloat(Inf)
           of "-inf", "-\\infty": newFloat(NegInf)
           of "none", "\\varnothing": newNone()
           else: nil
