import bignum

type
  Dy* = object
    m*: BigInt
    e*: int

  Iv* = object
    lo*, hi*: Dy

  IvError* = object of CatchableError

proc ivFail(msg: string) {.noreturn.} =
  raise newException(IvError, msg)

func dy*(i: int64): Dy = Dy(m: toBig(i), e: 0)
func dyB*(b: BigInt): Dy = Dy(m: b)

func dyF*(f: float64): Dy =
  let (m, e) = decompose(f)
  Dy(m: m, e: e)

func isZero*(d: Dy): bool = d.m.isZero
func sgn*(d: Dy): int = d.m.sign

func norm*(d: Dy): Dy =
  if d.m.isZero: return Dy(m: toBig(0), e: 0)
  let tz = trailingZeros(d.m)
  if tz == 0: d else: Dy(m: d.m shr tz, e: d.e + tz)

func mag*(d: Dy): int =
  bitLen(d.m) + d.e

func `-`*(d: Dy): Dy = Dy(m: -d.m, e: d.e)

func cmpDy*(a, b: Dy): int =
  let sa = a.m.sign
  let sb = b.m.sign
  if sa != sb: return (if sa < sb: -1 else: 1)
  if sa == 0: return 0
  let la = mag(a)
  let lb = mag(b)
  if la != lb: return (if la > lb: sa else: -sa)
  let e = min(a.e, b.e)
  cmp(a.m shl (a.e - e), b.m shl (b.e - e))

func `<`*(a, b: Dy): bool = cmpDy(a, b) < 0
func `<=`*(a, b: Dy): bool = cmpDy(a, b) <= 0
func `==`*(a, b: Dy): bool = cmpDy(a, b) == 0

func addExact*(a, b: Dy): Dy =
  if a.m.isZero: return b
  if b.m.isZero: return a
  let e = min(a.e, b.e)
  Dy(m: (a.m shl (a.e - e)) + (b.m shl (b.e - e)), e: e)

func mulExact*(a, b: Dy): Dy = Dy(m: a.m * b.m, e: a.e + b.e)

func roundDy*(d: Dy; p: int; up: bool): Dy =
  let bl = bitLen(d.m)
  if bl <= p: return d
  let sh = bl - p
  var q = d.m shr sh
  if up and (q shl sh) != d.m: q = q + toBig(1)
  Dy(m: q, e: d.e + sh)

func addRound*(a, b: Dy; p: int; up: bool): Dy =
  if a.m.isZero: return roundDy(b, p, up)
  if b.m.isZero: return roundDy(a, p, up)
  let la = mag(a)
  let lb = mag(b)
  if la > lb + p + 4 or lb > la + p + 4:
    let (big, small, lbig) = if la > lb: (a, b, la) else: (b, a, lb)
    let u = Dy(m: toBig(1), e: lbig - p - 3)
    if small.m.sign > 0:
      return (if up: roundDy(addExact(big, u), p, true) else: roundDy(big, p, false))
    return (if up: roundDy(big, p, true) else: roundDy(addExact(big, -u), p, false))
  roundDy(addExact(a, b), p, up)

func divRound*(a, b: Dy; p: int; up: bool): Dy =
  if a.m.isZero: return Dy(m: toBig(0), e: 0)
  let k = p + 3 + bitLen(b.m) - bitLen(a.m)
  let (num, den) = if k >= 0: (a.m shl k, b.m) else: (a.m, b.m shl (-k))
  var (q, r) = floorDivMod(num, den)
  if up and not r.isZero: q = q + toBig(1)
  roundDy(Dy(m: q, e: a.e - b.e - k), p, up)

func isqrt*(n: BigInt): BigInt =
  if n.isZero: return n
  var x = toBig(1) shl ((bitLen(n) + 1) div 2)
  while true:
    let y = (x + divmod(n, x).q) shr 1
    if cmp(y, x) >= 0: return x
    x = y

func sqrtRound*(a: Dy; p: int; up: bool): Dy =
  if a.m.isZero: return a
  var sh = max(0, 2 * p + 6 - bitLen(a.m))
  if ((a.e - sh) and 1) != 0: inc sh
  let m = a.m shl sh
  let e = a.e - sh
  var s = isqrt(m)
  if up and s * s != m: s = s + toBig(1)
  roundDy(Dy(m: s, e: e div 2), p, up)

func powRound(a: Dy; n: int; p: int; up: bool): Dy =
  result = dy(1)
  var base = roundDy(a, p, up)
  var k = n
  while k > 0:
    if (k and 1) == 1: result = roundDy(mulExact(result, base), p, up)
    k = k shr 1
    if k > 0: base = roundDy(mulExact(base, base), p, up)

func iv*(d: Dy): Iv = Iv(lo: d, hi: d)
func ivI*(i: int64): Iv = iv(dy(i))

func contains0*(a: Iv): bool = a.lo.sgn <= 0 and a.hi.sgn >= 0
func isPos*(a: Iv): bool = a.lo.sgn > 0
func isNeg*(a: Iv): bool = a.hi.sgn < 0

func ivRound*(a: Iv; p: int): Iv =
  Iv(lo: roundDy(a.lo, p, false), hi: roundDy(a.hi, p, true))

func ivNeg*(a: Iv): Iv = Iv(lo: -a.hi, hi: -a.lo)

func ivAdd*(a, b: Iv; p: int): Iv =
  Iv(lo: addRound(a.lo, b.lo, p, false), hi: addRound(a.hi, b.hi, p, true))

func ivSub*(a, b: Iv; p: int): Iv = ivAdd(a, ivNeg(b), p)

func ivMul*(a, b: Iv; p: int): Iv =
  let aPos = a.lo.m.sign >= 0
  let aNeg = a.hi.m.sign <= 0
  let bPos = b.lo.m.sign >= 0
  let bNeg = b.hi.m.sign <= 0
  var lo, hi: Dy
  if aPos:
    if bPos: (lo, hi) = (mulExact(a.lo, b.lo), mulExact(a.hi, b.hi))
    elif bNeg: (lo, hi) = (mulExact(a.hi, b.lo), mulExact(a.lo, b.hi))
    else: (lo, hi) = (mulExact(a.hi, b.lo), mulExact(a.hi, b.hi))
  elif aNeg:
    if bPos: (lo, hi) = (mulExact(a.lo, b.hi), mulExact(a.hi, b.lo))
    elif bNeg: (lo, hi) = (mulExact(a.hi, b.hi), mulExact(a.lo, b.lo))
    else: (lo, hi) = (mulExact(a.lo, b.hi), mulExact(a.lo, b.lo))
  else:
    if bPos: (lo, hi) = (mulExact(a.lo, b.hi), mulExact(a.hi, b.hi))
    elif bNeg: (lo, hi) = (mulExact(a.hi, b.lo), mulExact(a.lo, b.lo))
    else:
      let l1 = mulExact(a.lo, b.hi)
      let l2 = mulExact(a.hi, b.lo)
      let h1 = mulExact(a.lo, b.lo)
      let h2 = mulExact(a.hi, b.hi)
      lo = if l2 < l1: l2 else: l1
      hi = if h1 < h2: h2 else: h1
  Iv(lo: roundDy(lo, p, false), hi: roundDy(hi, p, true))

proc ivDiv*(a, b: Iv; p: int): Iv =
  if b.contains0: ivFail("0 is in a divisor's interval")
  var lo, hi: Dy
  var first = true
  for x in [a.lo, a.hi]:
    for y in [b.lo, b.hi]:
      let d = divRound(x, y, p, false)
      let u = divRound(x, y, p, true)
      if first or d < lo: lo = d
      if first or hi < u: hi = u
      first = false
  Iv(lo: lo, hi: hi)

func ivScale2*(a: Iv; k: int): Iv =
  Iv(lo: Dy(m: a.lo.m, e: a.lo.e + k), hi: Dy(m: a.hi.m, e: a.hi.e + k))

proc ivDivInt*(a: Iv; k: int64; p: int): Iv = ivDiv(a, ivI(k), p)

func ivWiden*(a: Iv; r: Dy): Iv =
  Iv(lo: addExact(a.lo, -r), hi: addExact(a.hi, r))

func ivHull*(a, b: Iv): Iv =
  Iv(lo: (if a.lo < b.lo: a.lo else: b.lo), hi: (if a.hi < b.hi: b.hi else: a.hi))

func ivAbsMax*(a: Iv): Dy =
  let l = if a.lo.sgn < 0: -a.lo else: a.lo
  let h = if a.hi.sgn < 0: -a.hi else: a.hi
  if l < h: h else: l

func ivMid*(a: Iv): Dy =
  let s = addExact(a.lo, a.hi)
  Dy(m: s.m, e: s.e - 1)

func ivRad*(a: Iv): Dy =
  let d = addExact(a.hi, -a.lo)
  Dy(m: d.m, e: d.e - 1)

proc ivSqrt*(a: Iv; p: int): Iv =
  if a.hi.sgn < 0: ivFail("the square root of a negative interval")
  let lo = if a.lo.sgn < 0: dy(0) else: a.lo
  Iv(lo: sqrtRound(lo, p, false), hi: sqrtRound(a.hi, p, true))

proc ivPowInt*(a: Iv; n: int; p: int): Iv =
  if n < 0: return ivDiv(ivI(1), ivPowInt(a, -n, p + 4), p)
  if n == 0: return ivI(1)
  if a.lo.sgn >= 0:
    return Iv(lo: powRound(a.lo, n, p, false), hi: powRound(a.hi, n, p, true))
  if a.hi.sgn <= 0:
    let lo = powRound(-a.hi, n, p, false)
    let hi = powRound(-a.lo, n, p, true)
    if (n and 1) == 0: return Iv(lo: lo, hi: hi)
    return Iv(lo: -hi, hi: -lo)
  let m = powRound(ivAbsMax(a), n, p, true)
  if (n and 1) == 0: return Iv(lo: dy(0), hi: m)
  Iv(lo: -powRound(-a.lo, n, p, true), hi: powRound(a.hi, n, p, true))

var ln2Cache {.threadvar.}: Iv
var ln2Prec {.threadvar.}: int
var piCache {.threadvar.}: Iv
var piPrec {.threadvar.}: int

proc atanhSeries(z: Iv; zmag: int; w: int): Iv =
  let z2 = ivMul(z, z, w)
  var term = z
  var s = z
  var i = 0
  while true:
    inc i
    term = ivMul(term, z2, w)
    s = ivAdd(s, ivDivInt(term, int64(2 * i + 1), w), w)
    if zmag * (2 * i + 3) < -(w + 2): break
  ivWiden(s, Dy(m: toBig(1), e: zmag * (2 * i + 3) + 1))

proc atanSeries(z: Iv; zmag: int; w: int): Iv =
  let z2 = ivMul(z, z, w)
  var term = z
  var s = z
  var i = 0
  while true:
    inc i
    term = ivMul(term, z2, w)
    let t = ivDivInt(term, int64(2 * i + 1), w)
    s = if (i and 1) == 1: ivSub(s, t, w) else: ivAdd(s, t, w)
    if zmag * (2 * i + 3) < -(w + 2): break
  ivWiden(s, Dy(m: toBig(1), e: zmag * (2 * i + 3)))

proc ln2Iv*(p: int): Iv =
  if ln2Prec >= p: return ivRound(ln2Cache, p + 4)
  let w = p + 24
  let third = ivDiv(ivI(1), ivI(3), w)
  ln2Cache = ivScale2(atanhSeries(third, -1, w), 1)
  ln2Prec = p
  ivRound(ln2Cache, p + 4)

proc piIv*(p: int): Iv =
  if piPrec >= p: return ivRound(piCache, p + 4)
  let w = p + 24
  let a = atanSeries(ivDiv(ivI(1), ivI(5), w), -2, w)
  let b = atanSeries(ivDiv(ivI(1), ivI(239), w), -7, w)
  piCache = ivSub(ivScale2(a, 4), ivScale2(b, 2), w)
  piPrec = p
  ivRound(piCache, p + 4)

proc expDy(x: Dy; p: int): Iv =
  if x.m.isZero: return ivI(1)
  let mx = mag(x)
  if mx > 40: ivFail("a number too large for e to its power")
  let s = max(0, mx + 10)
  let w = p + s + 24
  let r = iv(Dy(m: x.m, e: x.e - s))
  var term = ivI(1)
  var sum = ivI(1)
  var k = 0
  while true:
    inc k
    term = ivDivInt(ivMul(term, r, w), int64(k), w)
    sum = ivAdd(sum, term, w)
    if -10 * (k + 1) < -(w + 2): break
  sum = ivWiden(sum, Dy(m: toBig(1), e: -10 * (k + 1) + 1))
  for _ in 1 .. s: sum = ivMul(sum, sum, w)
  ivRound(sum, p + 4)

proc ivExp*(a: Iv; p: int): Iv =
  Iv(lo: expDy(a.lo, p).lo, hi: expDy(a.hi, p).hi)

proc lnDy(x: Dy; p: int): Iv =
  if x.m.sign <= 0: ivFail("the logarithm of a number that is not above 0")
  let k = mag(x) - 1
  let y = Dy(m: x.m, e: x.e - k)
  const j = 6
  let w = p + 2 * j + 30
  var yi = iv(y)
  for _ in 1 .. j: yi = ivSqrt(yi, w)
  let z = ivDiv(ivSub(yi, ivI(1), w), ivAdd(yi, ivI(1), w), w)
  var r = ivScale2(atanhSeries(z, -7, w), j + 1)
  if k != 0: r = ivAdd(r, ivMul(ivI(int64(k)), ln2Iv(w + 70), w), w)
  ivRound(r, p + 4)

proc ivLn*(a: Iv; p: int): Iv =
  if a.lo.sgn <= 0: ivFail("the logarithm of an interval reaching 0")
  Iv(lo: lnDy(a.lo, p).lo, hi: lnDy(a.hi, p).hi)

proc atanDy(x: Dy; p: int): Iv =
  if x.m.isZero: return ivI(0)
  let w = p + 40
  if mag(x) > 1:
    let inv = ivDiv(ivI(1), iv(x), w)
    let halfPi = ivScale2(piIv(w), -1)
    var a = atanDy(inv.lo, w)
    a = ivHull(a, atanDy(inv.hi, w))
    let r = if x.m.sign > 0: ivSub(halfPi, a, w) else: ivSub(ivNeg(halfPi), a, w)
    return ivRound(r, p + 4)
  var z = iv(x)
  for _ in 1 .. 8:
    z = ivDiv(z, ivAdd(ivI(1), ivSqrt(ivAdd(ivI(1), ivMul(z, z, w), w), w), w), w)
  let zm = mag(ivAbsMax(z))
  ivRound(ivScale2(atanSeries(z, zm, w), 8), p + 4)

proc ivAtan*(a: Iv; p: int): Iv =
  Iv(lo: atanDy(a.lo, p).lo, hi: atanDy(a.hi, p).hi)

proc sinCosSmall(r: Iv; w: int): tuple[s, c: Iv] =
  const h = 10
  let x = ivScale2(r, -h)
  let x2 = ivMul(x, x, w)
  var s = x
  var c = ivI(1)
  var ts = x
  var tc = ivI(1)
  var k = 0
  while true:
    inc k
    tc = ivDivInt(ivMul(tc, x2, w), int64((2 * k - 1) * (2 * k)), w)
    ts = ivDivInt(ivMul(ts, x2, w), int64((2 * k) * (2 * k + 1)), w)
    if (k and 1) == 1:
      c = ivSub(c, tc, w)
      s = ivSub(s, ts, w)
    else:
      c = ivAdd(c, tc, w)
      s = ivAdd(s, ts, w)
    if -10 * (2 * k + 2) < -(w + 2): break
  let rest = Dy(m: toBig(1), e: -10 * (2 * k + 2))
  s = ivWiden(s, rest)
  c = ivWiden(c, rest)
  for _ in 1 .. h:
    let s2 = ivScale2(ivMul(s, c, w), 1)
    let c2 = ivSub(ivI(1), ivScale2(ivMul(s, s, w), 1), w)
    s = s2
    c = c2
  (s, c)

proc sinCosDy(x: Dy; p: int): tuple[s, c: Iv] =
  if x.m.isZero: return (ivI(0), ivI(1))
  let mx = mag(x)
  if mx > 1100: ivFail("a number too large for its sine or cosine")
  let w = p + 2 * 10 + 40
  let wp = w + max(0, mx) + 8
  let halfPi = ivScale2(piIv(wp), -1)
  let q = ivDiv(iv(x), halfPi, max(mx, 0) + 16)
  let mid = ivMid(q)
  let km = Dy(m: mid.m, e: mid.e)
  var k: BigInt
  if km.e >= 0: k = km.m shl km.e
  else: k = (km.m + (toBig(1) shl (-km.e - 1))) shr (-km.e)
  let r = ivSub(iv(x), ivMul(iv(Dy(m: k, e: 0)), halfPi, wp), w)
  let (s, c) = sinCosSmall(r, w)
  let q4 = floorDivMod(k, toBig(4)).r.toInt64
  case q4
  of 0: (s, c)
  of 1: (c, ivNeg(s))
  of 2: (ivNeg(s), ivNeg(c))
  else: (ivNeg(c), s)

func clamp1(a: Iv): Iv =
  var r = a
  if r.hi > dy(1): r.hi = dy(1)
  if r.lo < dy(-1): r.lo = dy(-1)
  r

proc ivSin*(a: Iv; p: int): Iv =
  let (s, _) = sinCosDy(ivMid(a), p)
  clamp1(ivRound(ivWiden(s, ivRad(a)), p + 4))

proc ivCos*(a: Iv; p: int): Iv =
  let (_, c) = sinCosDy(ivMid(a), p)
  clamp1(ivRound(ivWiden(c, ivRad(a)), p + 4))
