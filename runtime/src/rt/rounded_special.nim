import bignum, intervals, rounded_math

proc settle(slow: proc (p: int): Iv; what: string): float64 =
  for p in [96, 192, 384, 768, 1536, 3072, 6144]:
    var a: Iv
    try:
      a = slow(p)
    except IvError:
      continue
    let lo = toFloatScaled(a.lo.m, a.lo.e)
    let hi = toFloatScaled(a.hi.m, a.hi.e)
    if cast[uint64](lo) == cast[uint64](hi): return lo
  raise newException(CRUndecided, "the correctly rounded value of " & what & " could not be settled")

proc nanV(): float64 = cast[float64](0x7FF8_0000_0000_0000'u64)
proc isNaNv(x: float64): bool = x != x

proc erfPos(x: Dy; p: int): Iv =
  let w = p + 24
  let X = iv(x)
  let x2 = iv(mulExact(x, x))
  let twoX2 = ivScale2(x2, 1)
  let fourX2 = mulExact(x, x).m shl 2
  var t = X
  var s = X
  var k = 0
  while true:
    t = ivDivInt(ivMul(t, twoX2, w), int64(2 * k + 3), w)
    s = ivAdd(s, t, w)
    inc k
    let ratioOk = cmpDy(Dy(m: fourX2, e: 2 * x.e), dy(int64(2 * k + 3))) <= 0
    if ratioOk and mag(t.hi) < mag(s.lo) - w:
      s = Iv(lo: s.lo, hi: addRound(s.hi, t.hi, w, true))
      break
    if k > 100_000: raise newException(IvError, "erf: too many terms")
  let e = ivExp(ivNeg(x2), w)
  let sp = ivSqrt(piIv(w), w)
  ivDiv(ivMul(ivScale2(s, 1), e, w), sp, p + 8)

proc crErf*(x: float64): float64 =
  if isNaNv(x): return x
  if x == 0.0: return x
  let neg = x < 0.0
  let a = abs(x)
  if a >= 6.0: return (if neg: -1.0 else: 1.0)
  let d = dyF(a)
  let r = settle(proc (p: int): Iv = erfPos(d, p), "erf")
  if neg: -r else: r

type BRat = tuple[n, d: BigInt]

var bern {.threadvar.}: seq[BRat]

proc bgcd(a, b: BigInt): BigInt =
  var x = abs(a)
  var y = abs(b)
  while not y.isZero:
    let r = divmod(x, y).r
    x = y
    y = r
  x

proc reduced(n, d: BigInt): BRat =
  var nn = n
  var dd = d
  if dd.isNeg:
    nn = -nn
    dd = -dd
  if nn.isZero: return (toBig(0), toBig(1))
  let g = bgcd(nn, dd)
  (divmod(nn, g).q, divmod(dd, g).q)

proc bernoulli(m: int): BRat =
  if bern.len == 0: bern.add (toBig(1), toBig(1))
  while bern.len <= m:
    let q = bern.len
    if q > 1 and q mod 2 == 1:
      bern.add (toBig(0), toBig(1))
      continue
    var sn = toBig(0)
    var sd = toBig(1)
    var c = toBig(1)
    for j in 0 ..< q:
      if not bern[j].n.isZero:
        let (bn, bd) = bern[j]
        let r = reduced(sn * bd + c * bn * sd, sd * bd)
        sn = r.n
        sd = r.d
      c = divmod(c * toBig(int64(q + 1 - j)), toBig(int64(j + 1))).q
    bern.add reduced(-sn, sd * toBig(int64(q + 1)))
  bern[m]

proc lnGammaBig(y: Dy; w: int): Iv =
  let Y = iv(y)
  let half = iv(Dy(m: toBig(1), e: -1))
  var r = ivSub(ivMul(ivSub(Y, half, w), ivLn(Y, w), w), Y, w)
  r = ivAdd(r, ivScale2(ivLn(ivScale2(piIv(w), 1), w), -1), w)
  let y2 = ivMul(Y, Y, w)
  var ypow = Y
  var k = 1
  while true:
    let (bn, bd) = bernoulli(2 * k)
    let den = ivMul(iv(dyB(bd * toBig(int64(2 * k * (2 * k - 1))))), ypow, w)
    let term = ivDiv(iv(dyB(bn)), den, w)
    if mag(ivAbsMax(term)) < -w:
      let b = ivAbsMax(term)
      r = Iv(lo: addRound(r.lo, -b, w, false), hi: addRound(r.hi, b, w, true))
      return r
    r = ivAdd(r, term, w)
    ypow = ivMul(ypow, y2, w)
    inc k
    if k > 2000: raise newException(IvError, "Gamma: the series did not settle")

proc gammaPos(x: Dy; p: int): Iv =
  let w0 = p + 30
  let target = max(12, w0 div 2)
  var n = 0
  var y = x
  while cmpDy(y, dy(int64(target))) < 0:
    y = addExact(y, dy(1))
    inc n
  let w = w0 + 2 * max(1, mag(y)) + 16
  let g = ivExp(lnGammaBig(y, w), w)
  if n == 0: return g
  var prod = iv(x)
  var z = x
  for j in 1 ..< n:
    z = addExact(z, dy(1))
    prod = ivMul(prod, iv(z), w)
  ivDiv(g, prod, p + 8)

proc isIntegral(d: Dy): bool = d.m.isZero or d.e >= 0 or trailingZeros(d.m) >= -d.e

proc floorDy(d: Dy): BigInt =
  if d.e >= 0: d.m shl d.e else: floorDivMod(d.m, toBig(1) shl (-d.e)).q

proc crGamma*(x: float64): float64 =
  if isNaNv(x): return x
  if x == Inf: return x
  if x == -Inf or x == 0.0: return nanV()
  let d = dyF(x)
  let integral = isIntegral(d)
  if integral and x < 0.0: return nanV()
  if x >= 172.0: return Inf
  if integral:
    var f = toBig(1)
    for k in 2 ..< int(x): f = f * toBig(int64(k))
    return toFloatScaled(f, 0)
  if x < -200.0:
    let fl = floorDy(d)
    let odd = not floorDivMod(fl, toBig(2)).r.isZero
    return (if odd: -0.0 else: 0.0)
  if x >= 0.5:
    return settle(proc (p: int): Iv = gammaPos(d, p), "Gamma")
  let n = floorDy(addExact(d, Dy(m: toBig(1), e: -1)))
  let f = addExact(d, Dy(m: -n, e: 0))
  let flip = not floorDivMod(n, toBig(2)).r.isZero
  let oneMinus = addExact(dy(1), -d)
  settle(proc (p: int): Iv =
    let w = p + 20
    var s = ivSin(ivMul(piIv(w), iv(f), w), w)
    if flip: s = ivNeg(s)
    ivDiv(piIv(w), ivMul(s, gammaPos(oneMinus, w), w), p + 8), "Gamma")

proc erfIvAt(t: Iv; p: int; exactEnds: bool): Iv =
  proc at(d: Dy): Iv =
    if d.isZero: return iv(d)
    if not exactEnds and cmpDy(d, dy(6)) >= 0:
      return Iv(lo: addExact(dy(1), Dy(m: toBig(-1), e: -55)), hi: dy(1))
    erfPos(d, p)
  Iv(lo: at(t.lo).lo, hi: at(t.hi).hi)

proc crNormPdf*(x, mu, s2: Dy): float64 =
  let d = addExact(x, -mu)
  let q = mulExact(d, d)
  if not q.isZero:
    let z = roundQuotient(q.m, s2.m, q.e - s2.e - 1)
    if z > 2000.0 or -z * 1.4427 - 0.5 * float64(mag(s2)) - 1.33 < -1100.0: return 0.0
  settle(proc (p: int): Iv =
    let w = p + 20 + max(0, mag(q) - mag(s2))
    let e = ivExp(ivNeg(ivDiv(iv(q), iv(Dy(m: s2.m, e: s2.e + 1)), w)), w)
    ivDiv(e, ivSqrt(ivMul(ivScale2(piIv(w), 1), iv(s2), w), w), p + 8), "a normal density")

proc crNormCdf*(x, mu, s2: Dy): float64 =
  let d = addExact(x, -mu)
  if d.isZero: return 0.5
  let neg = d.sgn < 0
  let ad = if neg: -d else: d
  let t2lo = roundQuotient(mulExact(ad, ad).m, s2.m, 2 * ad.e - s2.e - 1)
  if neg and t2lo > 760.0:
    return 0.0
  if not neg and t2lo > 37.0:
    return 1.0
  let extra = if neg: int(t2lo * 1.4427) + 8 else: 0
  settle(proc (p: int): Iv =
    let w = p + 24 + extra
    let t = ivDiv(iv(ad), ivSqrt(iv(Dy(m: s2.m, e: s2.e + 1)), w), w)
    let e = erfIvAt(t, w, neg)
    let r = if neg: ivSub(ivI(1), e, w) else: ivAdd(ivI(1), e, w)
    ivScale2(r, -1), "a normal distribution function")

proc crExpPdf*(x, lam: Dy): float64 =
  let y = mulExact(lam, x)
  if cmpDy(y, dy(1500)) > 0: return 0.0
  settle(proc (p: int): Iv =
    let w = p + 20 + max(0, mag(y))
    ivMul(iv(lam), ivExp(ivNeg(iv(y)), w), p + 8), "an exponential density")

proc crExpCdf*(x, lam: Dy): float64 =
  let y = mulExact(lam, x)
  if y.isZero: return 0.0
  if cmpDy(y, dy(40)) > 0: return 1.0
  let extra = max(0, -mag(y)) + 8
  settle(proc (p: int): Iv =
    let w = p + 20 + extra + max(0, mag(y))
    ivSub(ivI(1), ivExp(ivNeg(iv(y)), w), p + 8), "an exponential distribution function")

proc lnGammaPos(x: Dy; w: int): Iv =
  if cmpDy(x, Dy(m: toBig(1), e: -1)) < 0:
    return ivSub(lnGammaPos(addExact(x, dy(1)), w), ivLn(iv(x), w), w)
  let target = max(12, w div 2)
  var n = 0
  var y = x
  while cmpDy(y, dy(int64(target))) < 0:
    y = addExact(y, dy(1))
    inc n
  let w2 = w + 2 * max(1, mag(y)) + 16
  var r = lnGammaBig(y, w2)
  if n == 0: return r
  var prod = iv(x)
  var z = x
  for j in 1 ..< n:
    z = addExact(z, dy(1))
    prod = ivMul(prod, iv(z), w2)
  ivSub(r, ivLn(prod, w2), w2)

proc gammaZ(x, s: Dy; rate: bool; w: int): Iv =
  if rate: iv(mulExact(s, x)) else: ivDiv(iv(x), iv(s), w)

proc crGammaPdf*(x, k, s: Dy; rate: bool): float64 =
  let extra = 2 * max(0, mag(x) - min(0, mag(s))) + 2 * max(0, mag(k)) + 40
  settle(proc (p: int): Iv =
    let w = p + extra
    let z = gammaZ(x, s, rate, w)
    let km1 = ivSub(iv(k), ivI(1), w)
    var e = ivSub(ivMul(km1, ivLn(z, w), w), z, w)
    e = ivSub(e, lnGammaPos(k, w), w)
    e = if rate: ivAdd(e, ivLn(iv(s), w), w) else: ivSub(e, ivLn(iv(s), w), w)
    ivExp(e, p + 8), "a gamma density")

proc crGammaCdf*(x, k, s: Dy; rate: bool): float64 =
  let extra = 2 * max(0, mag(x) - min(0, mag(s))) + 2 * max(0, mag(k)) + 40
  block:
    let w = 96 + extra
    let z = gammaZ(x, s, rate, w)
    let km1 = ivSub(iv(k), ivI(1), w)
    if cmpDy(z.lo, addExact(k, dy(64))) > 0:
      var lb = ivSub(ivSub(ivMul(km1, ivLn(z, w), w), z, w), lnGammaPos(k, w), w)
      if km1.lo.sgn > 0:
        lb = ivSub(lb, ivLn(ivSub(ivI(1), ivDiv(km1, z, w), w), w), w)
      if cmpDy(lb.hi, dy(-39)) < 0: return 1.0
    if cmpDy(z.hi, Dy(m: toBig(1), e: 24)) > 0:
      raise newException(CRUndecided, "the gamma distribution function where both its shape " &
                         "and x / theta are above 2^24")
  settle(proc (p: int): Iv =
    let w = p + extra
    let z = gammaZ(x, s, rate, w)
    let kk = iv(k)
    var sum = ivI(1)
    var t = ivI(1)
    var n = 0'i64
    while true:
      inc n
      t = ivDiv(ivMul(t, z, w), ivAdd(kk, ivI(n), w), w)
      sum = ivAdd(sum, t, w)
      let r = ivDiv(z, ivAdd(kk, ivI(n + 1), w), w)
      if cmpDy(r.hi, Dy(m: toBig(1), e: -1)) < 0:
        let rest = ivDiv(ivMul(t, r, w), ivSub(ivI(1), r, w), w)
        if cmpDy(rest.hi, Dy(m: sum.lo.m, e: sum.lo.e - (w + 8))) < 0:
          sum = Iv(lo: sum.lo, hi: addRound(sum.hi, rest.hi, w, true))
          break
    let e = ivSub(ivSub(ivMul(kk, ivLn(z, w), w), z, w), lnGammaPos(addExact(k, dy(1)), w), w)
    var res = ivMul(ivExp(e, w), sum, p + 8)
    if cmpDy(res.hi, dy(1)) > 0: res.hi = dy(1)
    res, "a gamma distribution function")

proc crPoissonCdf*(k: int64; lam: Dy): float64 =
  let kd = dy(k)
  if cmpDy(kd, addExact(lam, dy(64))) > 0:
    let w = 96 + max(0, mag(lam)) + 64
    let L = iv(lam)
    var lb = ivSub(ivMul(ivI(k + 1), ivLn(L, w), w), L, w)
    lb = ivSub(lb, lnGammaPos(dy(k + 2), w), w)
    lb = ivSub(lb, ivLn(ivSub(ivI(1), ivDiv(L, ivI(k + 2), w), w), w), w)
    if cmpDy(lb.hi, dy(-39)) < 0: return 1.0
  if cmpDy(kd, lam) < 0:
    let w = 96 + max(0, mag(lam)) + 64
    let L = iv(lam)
    var ub = ivSub(ivMul(ivI(k), ivLn(L, w), w), L, w)
    ub = ivSub(ub, lnGammaPos(dy(k + 1), w), w)
    ub = ivAdd(ub, ivLn(ivI(k + 1), w), w)
    if cmpDy(ub.hi, dy(-760)) < 0: return 0.0
  if k > (1'i64 shl 20):
    raise newException(CRUndecided, "the Poisson distribution function at more than 2^20 " &
                       "where it is neither near 0 nor near 1")
  let extra = 2 * max(0, mag(lam)) + 40
  settle(proc (p: int): Iv =
    let w = p + extra
    let L = iv(lam)
    var t = ivI(1)
    var s = ivI(1)
    for i in 1'i64 .. k:
      t = ivDivInt(ivMul(t, L, w), i, w)
      s = ivAdd(s, t, w)
    var res = ivMul(s, ivExp(ivNeg(L), w), p + 8)
    if cmpDy(res.hi, dy(1)) > 0: res.hi = dy(1)
    res, "a Poisson distribution function")
