import std/bitops
import bignum, intervals, rounded_const

type
  Fl = object
    neg: bool
    hi, lo: uint64
    e: int

  CRUndecided* = object of CatchableError

const nanBits = 0x7FF8_0000_0000_0000'u64

proc nanF(): float64 {.inline.} = fromBits(nanBits)
proc infF(neg: bool): float64 {.inline.} =
  fromBits(0x7FF0_0000_0000_0000'u64 or (if neg: 0x8000_0000_0000_0000'u64 else: 0'u64))
proc zeroF(neg: bool): float64 {.inline.} =
  fromBits(if neg: 0x8000_0000_0000_0000'u64 else: 0'u64)
proc bitsOf(x: float64): uint64 {.inline.} = cast[uint64](x)
proc isNaNx(x: float64): bool {.inline.} = (bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64) > 0x7FF0_0000_0000_0000'u64
proc isInfx(x: float64): bool {.inline.} = (bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64) == 0x7FF0_0000_0000_0000'u64
proc isZerox(x: float64): bool {.inline.} = (bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64) == 0
proc signx(x: float64): bool {.inline.} = (bitsOf(x) shr 63) == 1
proc absx(x: float64): float64 {.inline.} = fromBits(bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64)
proc negx(x: float64): float64 {.inline.} = fromBits(bitsOf(x) xor 0x8000_0000_0000_0000'u64)
proc withSign(x: float64; neg: bool): float64 {.inline.} =
  fromBits((bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64) or (if neg: 0x8000_0000_0000_0000'u64 else: 0'u64))

proc expOf(x: float64): int {.inline.} =
  let b = bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64
  let be = int(b shr 52)
  if be > 0: return be - 1023
  63 - countLeadingZeroBits(b) - 1074

proc mantExp(x: float64): tuple[m: uint64, e: int] =
  let b = bitsOf(x) and 0x7FFF_FFFF_FFFF_FFFF'u64
  let be = int(b shr 52)
  var m = b and 0x000F_FFFF_FFFF_FFFF'u64
  if be > 0: return (m or (1'u64 shl 52), be - 1075)
  let s = countLeadingZeroBits(m) - 11
  (m shl s, -1074 - s)

proc mulWide(a, b: uint64): tuple[hi, lo: uint64] {.inline.} =
  var h, l: uint64
  {.emit: "unsigned __int128 p_ = (unsigned __int128)`a` * (unsigned __int128)`b`; `h` = (unsigned long long)(p_ >> 64); `l` = (unsigned long long)p_;".}
  (h, l)

proc divWide(hi, lo, d: uint64): tuple[q, r: uint64] {.inline.} =
  var q, r: uint64
  {.emit: "unsigned __int128 n_ = ((unsigned __int128)`hi` << 64) | (unsigned __int128)`lo`; `q` = (unsigned long long)(n_ / `d`); `r` = (unsigned long long)(n_ % `d`);".}
  (q, r)

proc isZ(a: Fl): bool {.inline.} = a.hi == 0 and a.lo == 0

proc norm(neg: bool; hi, lo: uint64; e: int): Fl =
  if hi == 0 and lo == 0: return Fl()
  let s = if hi != 0: countLeadingZeroBits(hi) else: 64 + countLeadingZeroBits(lo)
  if s == 0: return Fl(neg: neg, hi: hi, lo: lo, e: e)
  if s >= 64: return Fl(neg: neg, hi: lo shl (s - 64), lo: 0, e: e - s)
  Fl(neg: neg, hi: (hi shl s) or (lo shr (64 - s)), lo: lo shl s, e: e - s)

proc fl(x: uint64; e = 0; neg = false): Fl = norm(neg, 0, x, e)
proc flI(k: int64): Fl =
  if k < 0: fl(uint64(-(k + 1)) + 1, 0, true) else: fl(uint64(k))

proc flD(x: float64): Fl =
  if isZerox(x): return Fl()
  let (m, e) = mantExp(x)
  fl(m, e, signx(x))

proc `-`(a: Fl): Fl {.inline.} =
  result = a
  if not a.isZ: result.neg = not a.neg

proc scale(a: Fl; k: int): Fl {.inline.} =
  result = a
  if not a.isZ: result.e += k

proc toBigFl(a: Fl): BigInt = fromU128(a.hi, a.lo, a.neg)

proc flB(b: BigInt; e: int): Fl =
  if b.isZero: return Fl()
  let n = bitLen(b)
  let a = abs(b)
  if n > 128:
    let (h, l) = low128(a shr (n - 128))
    return Fl(neg: b.isNeg, hi: h, lo: l, e: e + n - 128)
  let (h, l) = low128(a)
  norm(b.isNeg, h, l, e)

proc mul(a, b: Fl): Fl =
  if a.isZ or b.isZ: return Fl()
  let (h00, _) = mulWide(a.lo, b.lo)
  let (h01, l01) = mulWide(a.lo, b.hi)
  let (h10, l10) = mulWide(a.hi, b.lo)
  let (h11, l11) = mulWide(a.hi, b.hi)
  var c1 = 0'u64
  var w1 = h00 + l01
  if w1 < l01: inc c1
  w1 += l10
  if w1 < l10: inc c1
  var c2 = 0'u64
  var w2 = h01 + h10
  if w2 < h10: inc c2
  w2 += l11
  if w2 < l11: inc c2
  w2 += c1
  if w2 < c1: inc c2
  let w3 = h11 + c2
  let ng = a.neg xor b.neg
  if (w3 shr 63) == 1:
    Fl(neg: ng, hi: w3, lo: w2, e: a.e + b.e + 128)
  else:
    Fl(neg: ng, hi: (w3 shl 1) or (w2 shr 63), lo: (w2 shl 1) or (w1 shr 63), e: a.e + b.e + 127)

proc magLess(a, b: Fl): bool =
  if a.e != b.e: return a.e < b.e
  if a.hi != b.hi: return a.hi < b.hi
  a.lo < b.lo

proc add(a, b: Fl): Fl =
  if a.isZ: return b
  if b.isZ: return a
  var x = a
  var y = b
  if magLess(x, y): swap(x, y)
  let d = x.e - y.e
  var yh, yl: uint64
  if d >= 128: (yh, yl) = (0'u64, 0'u64)
  elif d >= 64: (yh, yl) = (0'u64, y.hi shr (d - 64))
  elif d > 0: (yh, yl) = (y.hi shr d, (y.lo shr d) or (y.hi shl (64 - d)))
  else: (yh, yl) = (y.hi, y.lo)
  if x.neg == y.neg:
    let l = x.lo + yl
    let c = if l < yl: 1'u64 else: 0'u64
    let s1 = x.hi + yh
    let o1 = s1 < yh
    let h = s1 + c
    let o2 = h < c
    if o1 or o2:
      return Fl(neg: x.neg, hi: (h shr 1) or (1'u64 shl 63), lo: (l shr 1) or (h shl 63), e: x.e + 1)
    return Fl(neg: x.neg, hi: h, lo: l, e: x.e)
  let l = x.lo - yl
  let br = if x.lo < yl: 1'u64 else: 0'u64
  let h = x.hi - yh - br
  norm(x.neg, h, l, x.e)

proc sub(a, b: Fl): Fl {.inline.} = add(a, -b)

proc divF(a, b: Fl): Fl =
  if a.isZ: return Fl()
  let q = floorDivMod(fromU128(a.hi, a.lo) shl 130, fromU128(b.hi, b.lo)).q
  var r = flB(q, a.e - b.e - 130)
  r.neg = a.neg xor b.neg
  r

proc ge1(a: Fl): bool {.inline.} = not a.neg and not a.isZ and a.e >= -127

proc fromConst(c: (string, int)): Fl = flB(parseBigInt(c[0]), -c[1])

let
  flOne = fl(1)
  flPi = fromConst(crPi)
  flPi2 = scale(flPi, -1)
  flLn2 = fromConst(crLn2)
  flInvLn2 = fromConst(crInvLn2)
  flInvLn10 = fromConst(crInvLn10)
  bigLn2 = parseBigInt(crLn2[0])
  bigTwoOverPi = parseBigInt(crTwoOverPi[0])
  bigTwoOverPi400 = bigTwoOverPi shr 1000

proc invFactTable(): seq[Fl] =
  var f = toBig(1)
  for n in 0 .. 40:
    if n > 0: f = f * toBig(int64(n))
    result.add flB(floorDivMod(toBig(1) shl (140 + bitLen(f)), f).q, -(140 + bitLen(f)))

proc invOddTable(): seq[Fl] =
  for j in 0 .. 40:
    let d = toBig(int64(2 * j + 1))
    result.add flB(floorDivMod(toBig(1) shl 140, d).q, -140)

proc atanTableFl(): seq[Fl] =
  result.add Fl()
  for c in crAtanTable: result.add fromConst(c)

let
  invFact = invFactTable()
  invOdd = invOddTable()
  atanTab = atanTableFl()

proc decide(v: Fl; neg = false): tuple[ok: bool, r: float64] =
  if v.isZ: return (false, 0.0)
  let ng = v.neg xor neg
  let r = (v.hi shr 36) + 1
  let l0 = v.lo - r
  let l1 = v.hi - (if v.lo < r: 1'u64 else: 0'u64)
  let a = roundBits128(ng, l1, l0, false, v.e)
  let h0 = v.lo + r
  let c = if h0 < r: 1'u64 else: 0'u64
  let h1 = v.hi + c
  let b =
    if c == 1 and h1 == 0: roundBits128(ng, 1'u64 shl 63, h0 shr 1, (h0 and 1) != 0, v.e + 1)
    else: roundBits128(ng, h1, h0, false, v.e)
  if a == b: (true, fromBits(a)) else: (false, 0.0)

proc decideIv(a: Iv): tuple[ok: bool, r: float64] =
  let lo = toFloatScaled(a.lo.m, a.lo.e)
  let hi = toFloatScaled(a.hi.m, a.hi.e)
  if bitsOf(lo) == bitsOf(hi): (true, lo) else: (false, 0.0)

var crForceSlow* = false
var crSlowCount* {.threadvar.}: int

proc ziv(fast: Fl; neg: bool; slow: proc (p: int): Iv; what: string): float64 =
  if not crForceSlow:
    let (ok, r) = decide(fast, neg)
    if ok: return r
  inc crSlowCount
  for p in [192, 384, 768, 1536, 3072, 6144]:
    var a: Iv
    try:
      a = slow(p)
    except IvError:
      continue
    let (ok2, r2) = decideIv(a)
    if ok2: return r2
  raise newException(CRUndecided, "the correctly rounded value of " & what & " could not be settled")

proc expCoreT(tm: BigInt; te: int): Fl =
  let T = if te + 256 >= 0: tm shl (te + 256) else: tm shr (-(te + 256))
  let k = floorDivMod(T * toBig(2) + bigLn2, bigLn2 * toBig(2)).q
  let R = T - k * bigLn2
  let r = flB(R, -256)
  var acc = invFact[27]
  for n in countdown(26, 0):
    acc = add(mul(acc, r), invFact[n])
  scale(acc, int(k.toInt64))

proc expCore(x: float64): Fl =
  let (m, e) = decompose(x)
  expCoreT(m, e)

proc lnCore(x: float64): Fl =
  var (m, e) = mantExp(x)
  var k = e + 52
  var b = 1'u64 shl 52
  if m > 6369051672525772'u64:
    b = 1'u64 shl 53
    k += 1
  let num = if m >= b: m - b else: b - m
  let den = m + b
  var s: Fl
  if num == 0:
    s = Fl()
  else:
    let (_, r2) = divWide(0, num, den)
    let (q1, r1) = divWide(r2, 0, den)
    let (q0, r0) = divWide(r1, 0, den)
    let (qm, _) = divWide(r0, 0, den)
    s = flB((fromU128(q1, q0) shl 64) + toBigU(qm), -192)
    s.neg = m < b
  var lny = Fl()
  if not s.isZ:
    let u = mul(s, s)
    var acc = invOdd[25]
    for j in countdown(24, 0):
      acc = add(mul(acc, u), invOdd[j])
    lny = scale(mul(s, acc), 1)
  if k == 0: return lny
  add(mul(flI(int64(k)), flLn2), lny)

proc reducePi2(x: float64): tuple[q: int, r: Fl] =
  let (m, e) = decompose(absx(x))
  let (T, K) = if e <= 47: (bigTwoOverPi400, 400) else: (bigTwoOverPi, 1400)
  let P = m * T
  let s = K - e
  let ip = P shr s
  var F = P - (ip shl s)
  var n = floorDivMod(ip, toBig(4)).r.toInt64
  if F >= (toBig(1) shl (s - 1)):
    F = F - (toBig(1) shl s)
    n = (n + 1) and 3
  (int(n), mul(flB(F, -s), flPi2))

proc sinCosR(r: Fl): tuple[s, c: Fl] =
  let u = mul(r, r)
  var a = invFact[33]
  for j in countdown(15, 0):
    a = sub(invFact[2 * j + 1], mul(u, a))
  var b = invFact[34]
  for j in countdown(16, 0):
    b = sub(invFact[2 * j], mul(u, b))
  (mul(r, a), b)

proc atanCore(t: Fl): Fl =
  if t.isZ: return Fl()
  var z = t
  let inv = t.ge1 and not (t.e == -127 and t.hi == (1'u64 shl 63) and t.lo == 0)
  if inv: z = divF(flOne, t)
  var j = 0
  let sh = -(z.e + 6)
  if sh <= 0: j = 64
  elif sh <= 128:
    let half = toBig(1) shl (sh - 1)
    j = int(((fromU128(z.hi, z.lo) + half) shr sh).toInt64)
  if j > 64: j = 64
  var d = z
  if j > 0:
    let c = fl(uint64(j), -6)
    d = divF(sub(z, c), add(flOne, mul(z, c)))
  var res = d
  if not d.isZ:
    let u = mul(d, d)
    var acc = invOdd[9]
    for k in countdown(8, 0):
      acc = sub(invOdd[k], mul(u, acc))
    res = mul(d, acc)
  if j > 0: res = add(atanTab[j], res)
  if inv: res = sub(flPi2, res)
  res

proc ivX(x: float64): Iv = iv(dyF(x))

proc piCR(): float64 = ziv(flPi, false, proc (p: int): Iv = piIv(p), "pi")

const tinyOdd = 3.725290298461914e-09

proc crExp*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return (if signx(x): 0.0 else: x)
  if absx(x) < 5.551115123125783e-17: return 1.0
  if x > 1100.0: return infF(false)
  if x < -1100.0: return 0.0
  ziv(expCore(x), false, proc (p: int): Iv = ivExp(ivX(x), p), "exp")

proc crLn*(x: float64): float64 =
  if isNaNx(x): return x
  if isZerox(x): return infF(true)
  if signx(x): return nanF()
  if isInfx(x): return x
  if x == 1.0: return 0.0
  ziv(lnCore(x), false, proc (p: int): Iv = ivLn(ivX(x), p), "ln")

proc crLog2*(x: float64): float64 =
  if isNaNx(x): return x
  if isZerox(x): return infF(true)
  if signx(x): return nanF()
  if isInfx(x): return x
  let (m, e) = mantExp(x)
  if m == (1'u64 shl 52): return float64(e + 52)
  ziv(mul(lnCore(x), flInvLn2), false,
      proc (p: int): Iv = ivDiv(ivLn(ivX(x), p), ln2Iv(p), p), "log2")

proc crLog10*(x: float64): float64 =
  if isNaNx(x): return x
  if isZerox(x): return infF(true)
  if signx(x): return nanF()
  if isInfx(x): return x
  var p10 = 1.0
  for k in 0 .. 22:
    if x == p10: return float64(k)
    p10 = p10 * 10.0
  ziv(mul(lnCore(x), flInvLn10), false,
      proc (p: int): Iv = ivDiv(ivLn(ivX(x), p), ivLn(ivI(10), p), p), "log10")

proc commonBase(a, b: BigInt): tuple[ok: bool, t, s: int] =
  if a == b: return (true, 1, 1)
  if a < b:
    let (ok, t, s) = commonBase(b, a)
    return (ok, s, t)
  let (q, r) = floorDivMod(a, b)
  if not r.isZero: return (false, 0, 0)
  if q == toBig(1): return (true, 1, 1)
  let (ok, t1, s1) = commonBase(q, b)
  (ok, t1 + s1, s1)

proc lnSign(x: float64): int =
  if x > 1.0: 1 elif x < 1.0: -1 else: 0

proc crLogBase*(x, b: float64): float64 =
  if isNaNx(x) or isNaNx(b) or signx(x) and not isZerox(x) or signx(b) and not isZerox(b):
    return nanF()
  let xs = isZerox(x) or isInfx(x) or x == 1.0
  let bs = isZerox(b) or isInfx(b) or b == 1.0
  if xs or bs:
    let lxInf = isZerox(x) or isInfx(x)
    let lbInf = isZerox(b) or isInfx(b)
    let sx = if isZerox(x): -1 elif isInfx(x): 1 else: lnSign(x)
    let sb = if isZerox(b): -1 elif isInfx(b): 1 else: lnSign(b)
    if sb == 0: return (if sx == 0: nanF() else: infF(sx < 0))
    if lxInf and lbInf: return nanF()
    if lxInf: return infF(sx * sb < 0)
    if lbInf: return zeroF(sx * sb < 0)
    return zeroF(sb < 0)
  let (mx0, ex) = decompose(x)
  let (mb0, eb) = decompose(b)
  let mx = abs(mx0)
  let mb = abs(mb0)
  let one = toBig(1)
  if mb == one:
    if mx == one: return roundQuotient(toBig(int64(ex)), toBig(int64(eb)), 0)
  elif mx != one:
    let (ok, t, s) = commonBase(mx, mb)
    if ok and int64(ex) * int64(s) == int64(eb) * int64(t):
      return roundQuotient(toBig(int64(t)), toBig(int64(s)), 0)
  ziv(divF(lnCore(x), lnCore(b)), false,
      proc (p: int): Iv = ivDiv(ivLn(ivX(x), p), ivLn(ivX(b), p), p), "a logarithm")

proc crSin*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return nanF()
  if absx(x) < tinyOdd: return x
  let (q, r) = reducePi2(x)
  let (s, c) = sinCosR(r)
  let v = case q
          of 0: s
          of 1: c
          of 2: -s
          else: -c
  ziv(v, signx(x), proc (p: int): Iv =
      let a = ivSin(ivX(absx(x)), p)
      if signx(x): ivNeg(a) else: a, "sin")

proc crCos*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return nanF()
  if absx(x) < tinyOdd: return 1.0
  let (q, r) = reducePi2(x)
  let (s, c) = sinCosR(r)
  let v = case q
          of 0: c
          of 1: -s
          of 2: -c
          else: s
  ziv(v, false, proc (p: int): Iv = ivCos(ivX(absx(x)), p), "cos")

proc crTan*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return nanF()
  if absx(x) < tinyOdd: return x
  let (q, r) = reducePi2(x)
  let (s, c) = sinCosR(r)
  let v = if (q and 1) == 0: divF(s, c) else: -divF(c, s)
  ziv(v, signx(x), proc (p: int): Iv =
      let a = ivX(absx(x))
      let t = ivDiv(ivSin(a, p + 8), ivCos(a, p + 8), p)
      if signx(x): ivNeg(t) else: t, "tan")

proc crAtan*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return withSign(piCR() / 2.0, signx(x))
  if absx(x) < tinyOdd: return x
  ziv(atanCore(flD(absx(x))), signx(x), proc (p: int): Iv =
      let a = ivAtan(ivX(absx(x)), p)
      if signx(x): ivNeg(a) else: a, "atan")

proc crAsin*(x: float64): float64 =
  if isNaNx(x): return x
  let ax = absx(x)
  if ax > 1.0: return nanF()
  if ax == 1.0: return withSign(piCR() / 2.0, signx(x))
  if ax < tinyOdd: return x
  let (m0, e0) = decompose(ax)
  let m = abs(m0)
  let D = (toBig(1) shl (-2 * e0)) - m * m
  let S = isqrt(D shl 262)
  let z = divF(flB(m, 131), flB(S, 0))
  ziv(atanCore(z), signx(x), proc (p: int): Iv =
      let xi = ivX(ax)
      let w = ivSqrt(iv(Dy(m: D, e: 2 * e0)), p + 8)
      let a = ivAtan(ivDiv(xi, w, p + 8), p)
      if signx(x): ivNeg(a) else: a, "asin")

proc crAcos*(x: float64): float64 =
  if isNaNx(x): return x
  let ax = absx(x)
  if ax > 1.0: return nanF()
  if x == 1.0: return 0.0
  if x == -1.0: return piCR()
  if isZerox(x): return piCR() / 2.0
  let (m, e) = decompose(x)
  let p2 = toBig(1) shl (-e)
  let N = p2 - m
  let D = p2 + m
  let S = isqrt((N * D) shl 262)
  let w = divF(flB(S, -131), flB(D, 0))
  ziv(scale(atanCore(w), 1), false, proc (p: int): Iv =
      let wi = ivSqrt(ivDiv(iv(Dy(m: N, e: 0)), iv(Dy(m: D, e: 0)), p + 8), p + 8)
      ivScale2(ivAtan(wi, p), 1), "acos")

proc crAtan2*(y, x: float64): float64 =
  if isNaNx(x) or isNaNx(y): return nanF()
  let ny = signx(y)
  if isZerox(y):
    if signx(x): return withSign(piCR(), ny)
    return y
  if isZerox(x): return withSign(piCR() / 2.0, ny)
  if isInfx(y):
    if isInfx(x):
      if not signx(x): return withSign(piCR() / 4.0, ny)
      return withSign(ziv(scale(mul(flPi, fl(3)), -2), false,
                          proc (p: int): Iv = ivScale2(ivMul(piIv(p), ivI(3), p), -2), "3 pi/4"), ny)
    return withSign(piCR() / 2.0, ny)
  if isInfx(x):
    if signx(x): return withSign(piCR(), ny)
    return zeroF(ny)
  let (my, ey) = decompose(absx(y))
  let (mx, ex) = decompose(absx(x))
  if not signx(x) and ey - ex + bitLen(my) - bitLen(mx) < -30:
    let num = my
    let den = mx
    let d = ey - ex
    let hiF = roundQuotient(num, den, d)
    let n3 = num * num * num
    let lo =
      if d <= 0: roundQuotient(toBig(3) * num * den * den * (toBig(1) shl (-2 * d)) - n3,
                               toBig(3) * den * den * den * (toBig(1) shl (-2 * d)), d)
      else: roundQuotient(toBig(3) * num * den * den - n3 * (toBig(1) shl (2 * d)),
                          toBig(3) * den * den * den, d)
    if bitsOf(lo) == bitsOf(hiF): return withSign(hiF, ny)
  let z = flB(floorDivMod(my shl 140, mx).q, ey - ex - 140)
  let a = atanCore(z)
  let v = if signx(x): sub(flPi, a) else: a
  ziv(v, ny, proc (p: int): Iv =
      let t = ivAtan(ivDiv(ivX(absx(y)), ivX(absx(x)), p + 8), p + 8)
      let r = if signx(x): ivSub(piIv(p + 8), t, p) else: t
      if ny: ivNeg(r) else: r, "atan2")

proc sinhSeries(x: Fl): Fl =
  let u = mul(x, x)
  var a = invFact[37]
  for j in countdown(17, 0):
    a = add(invFact[2 * j + 1], mul(u, a))
  mul(x, a)

proc coshSeries(x: Fl): Fl =
  let u = mul(x, x)
  var a = invFact[36]
  for j in countdown(17, 0):
    a = add(invFact[2 * j], mul(u, a))
  a

proc crSinh*(x: float64): float64 =
  if isNaNx(x) or isInfx(x): return x
  let ax = absx(x)
  if ax < tinyOdd: return x
  if ax > 1100.0: return infF(signx(x))
  var v: Fl
  if ax <= 1.0: v = sinhSeries(flD(ax))
  else:
    let E = expCore(ax)
    v = scale(sub(E, divF(flOne, E)), -1)
  ziv(v, signx(x), proc (p: int): Iv =
      let a = ivScale2(ivSub(ivExp(ivX(ax), p + 8), ivExp(ivX(negx(ax)), p + 8), p + 8), -1)
      if signx(x): ivNeg(a) else: a, "sinh")

proc crCosh*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return absx(x)
  let ax = absx(x)
  if ax < tinyOdd: return 1.0
  if ax > 1100.0: return infF(false)
  var v: Fl
  if ax <= 1.0: v = coshSeries(flD(ax))
  else:
    let E = expCore(ax)
    v = scale(add(E, divF(flOne, E)), -1)
  ziv(v, false, proc (p: int): Iv =
      ivScale2(ivAdd(ivExp(ivX(ax), p + 8), ivExp(ivX(negx(ax)), p + 8), p + 8), -1), "cosh")

proc crTanh*(x: float64): float64 =
  if isNaNx(x): return x
  if isInfx(x): return withSign(1.0, signx(x))
  let ax = absx(x)
  if ax < tinyOdd: return x
  if ax > 40.0: return withSign(1.0, signx(x))
  var v: Fl
  if ax <= 1.0:
    let f = flD(ax)
    v = divF(sinhSeries(f), coshSeries(f))
  else:
    let (m, e) = decompose(ax)
    let E = expCoreT(m, e + 1)
    v = divF(sub(E, flOne), add(E, flOne))
  ziv(v, signx(x), proc (p: int): Iv =
      let e2 = ivExp(ivScale2(ivX(ax), 1), p + 8)
      let a = ivDiv(ivSub(e2, ivI(1), p + 8), ivAdd(e2, ivI(1), p + 8), p)
      if signx(x): ivNeg(a) else: a, "tanh")

proc isOddInt(y: float64): bool =
  if isNaNx(y) or isInfx(y) or isZerox(y): return false
  let (m, e) = mantExp(y)
  if e > 0: return false
  if e < -52: return false
  let sh = -e
  ((m shr sh) and 1) == 1 and (m and ((1'u64 shl sh) - 1)) == 0

proc isInt(y: float64): bool =
  if isNaNx(y) or isInfx(y): return false
  if isZerox(y): return true
  let (m, e) = mantExp(y)
  if e >= 0: return true
  if e < -52: return false
  (m and ((1'u64 shl (-e)) - 1)) == 0

proc exactPow2(neg: bool; E: int64): float64 =
  if E > 1100: return infF(neg)
  if E < -1200: return zeroF(neg)
  fromBits(roundBits128(neg, 0, 1, false, int(E)))

proc crPow*(x, y: float64): float64 =
  if isZerox(y): return 1.0
  if x == 1.0: return 1.0
  if isNaNx(x) or isNaNx(y): return nanF()
  if isInfx(y):
    let ax = absx(x)
    if ax == 1.0: return 1.0
    if (ax < 1.0) == (not signx(y)): return 0.0
    return infF(false)
  let odd = isOddInt(y)
  if isInfx(x):
    if not signx(x): return (if signx(y): 0.0 else: infF(false))
    if not signx(y): return (if odd: infF(true) else: infF(false))
    return (if odd: zeroF(true) else: 0.0)
  if isZerox(x):
    if signx(y): return (if odd: infF(signx(x)) else: infF(false))
    return (if odd: x else: 0.0)
  let whole = isInt(y)
  if signx(x) and not whole: return nanF()
  let neg = signx(x) and odd
  let ax = absx(x)
  let (mx0, ex) = decompose(ax)
  let mx = abs(mx0)
  let one = toBig(1)
  let (my0, ey) = decompose(absx(y))
  let my = abs(my0)
  let ypos = not signx(y)
  if ey >= 0:
    if mx == one:
      if ex == 0: return withSign(1.0, neg)
      if ey > 20 or bitLen(my) > 40: return (if (ex > 0) == ypos: infF(neg) else: zeroF(neg))
      let Y = my.toInt64 shl ey
      return exactPow2(neg, int64(ex) * (if ypos: Y else: -Y))
    if ey <= 12 and bitLen(my) <= 13:
      let Y = int(my.toInt64 shl ey)
      if bitLen(mx) * Y <= 4096:
        let P = pow(mx, Y)
        let E = ex * Y
        let r = if ypos: toFloatScaled(P, E) else: roundQuotient(one, P, -E)
        return withSign(r, neg)
  else:
    let f = -ey
    var R = mx
    var ok = true
    var i = 0
    while i < f:
      if R == one: break
      let s = isqrt(R)
      if s * s != R:
        ok = false
        break
      R = s
      inc i
    if ok and (int64(ex) mod (1'i64 shl min(f, 62)) == 0) and f <= 62:
      let E0 = ex div (1 shl f)
      if R == one:
        if bitLen(my) <= 40:
          let Y = my.toInt64
          return exactPow2(false, int64(E0) * (if ypos: Y else: -Y))
      elif bitLen(my) <= 13 and bitLen(R) * int(my.toInt64) <= 4096:
        let Y = int(my.toInt64)
        let P = pow(R, Y)
        return (if ypos: toFloatScaled(P, E0 * Y) else: roundQuotient(one, P, -E0 * Y))
  let L = lnCore(ax)
  let t = mul(flD(y), L)
  if t.e + 128 > 11:
    return (if t.neg: zeroF(neg) else: infF(neg))
  let tb = toBigFl(t)
  let v = expCoreT(tb, t.e)
  ziv(v, neg, proc (p: int): Iv =
      ivExp(ivMul(ivX(y), ivLn(ivX(ax), p + 16), p + 16), p), "pow")

proc truncX(x: float64): float64 =
  if isNaNx(x) or isInfx(x) or isZerox(x): return x
  let e = expOf(x)
  if e >= 52: return x
  if e < 0: return zeroF(signx(x))
  let mask = (1'u64 shl (52 - e)) - 1
  fromBits(bitsOf(x) and not mask)

proc crFloor*(x: float64): float64 =
  let t = truncX(x)
  if signx(x) and t != x: t - 1.0 else: t

proc crCeil*(x: float64): float64 =
  let t = truncX(x)
  if not signx(x) and t != x: t + 1.0
  elif signx(x) and isZerox(t): zeroF(true)
  else: t

proc crRound*(x: float64): float64 =
  let t = truncX(x)
  if t == x: return x
  let f = absx(x - t)
  if f >= 0.5: (if signx(x): t - 1.0 else: t + 1.0)
  else: (if isZerox(t): zeroF(signx(x)) else: t)
