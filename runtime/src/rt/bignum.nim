import std/bitops

type
  BigInt* = object
    neg: bool
    mag: seq[uint32]

  NumResult* = object
    isInt*: bool
    i*: int64
    f*: float64

const
  M32 = 0xFFFF_FFFF'u64
  B32 = 0x1_0000_0000'u64
  signBit = 0x8000_0000_0000_0000'u64
  expMask = 0x7FF0_0000_0000_0000'u64
  fracMask = 0x000F_FFFF_FFFF_FFFF'u64
  twoP53i = 9007199254740992'i64
  twoP53u = 9007199254740992'u64
  twoP63u = 0x8000_0000_0000_0000'u64
  twoP53f = 9007199254740992.0
  twoP63f = 9223372036854775808.0
  twoP64f = 18446744073709551616.0

func lo32(x: uint64): uint32 {.inline.} = uint32(x and M32)

func fromBits*(b: uint64): float64 {.inline.} = cast[float64](b)
func toBits(x: float64): uint64 {.inline.} = cast[uint64](x)

func signedZero(neg: bool): float64 {.inline.} =
  fromBits(if neg: signBit else: 0'u64)

func signedInf(neg: bool): float64 {.inline.} =
  fromBits(if neg: signBit or expMask else: expMask)

func nanF(): float64 {.inline.} = fromBits(0x7FF8_0000_0000_0000'u64)

func signBitF(x: float64): bool {.inline.} = (toBits(x) and signBit) != 0
func absBits(x: float64): uint64 {.inline.} = toBits(x) and not signBit
func isNaNF(x: float64): bool {.inline.} = absBits(x) > expMask
func isInfF(x: float64): bool {.inline.} = absBits(x) == expMask
func isFiniteF(x: float64): bool {.inline.} = absBits(x) < expMask

func uabs(a: int64): uint64 {.inline.} =
  if a < 0: 0'u64 - cast[uint64](a) else: cast[uint64](a)

func fits53(a: int64): bool {.inline.} = a >= -twoP53i and a <= twoP53i

func bitLen64(x: uint64): int {.inline.} =
  if x == 0: 0 else: 64 - countLeadingZeroBits(x)

func intRes(i: int64): NumResult {.inline.} = NumResult(isInt: true, i: i)
func floatRes(f: float64): NumResult {.inline.} = NumResult(isInt: false, f: f)

func decompRaw(x: float64): tuple[neg: bool, m: uint64, e: int] {.inline.} =
  let b = toBits(x)
  let be = int((b shr 52) and 0x7FF'u64)
  let frac = b and fracMask
  if be == 0: ((b and signBit) != 0, frac, -1074)
  else: ((b and signBit) != 0, frac or (1'u64 shl 52), be - 1075)

func roundBits(neg: bool; q: uint64; sticky: bool; e: int): uint64 =
  let s = if neg: signBit else: 0'u64
  if e > 1100: return s or expMask
  if e < -1200: return s
  let L = bitLen64(q)
  let top = L - 1 + e
  if top > 1023: return s or expMask
  var ulpE = top - 52
  if ulpE < -1074: ulpE = -1074
  let sh = ulpE - e
  var m: uint64
  if sh <= 0:
    m = q shl (-sh)
  elif sh > L:
    return s
  elif sh == L:
    m = (if q > (1'u64 shl (L - 1)) or sticky: 1'u64 else: 0'u64)
  else:
    m = q shr sh
    let r = q and ((1'u64 shl sh) - 1)
    let half = 1'u64 shl (sh - 1)
    if r > half or (r == half and (sticky or (m and 1) == 1)):
      inc m
  if m == 0: return s
  if m == (1'u64 shl 53):
    m = 1'u64 shl 52
    inc ulpE
  if m >= (1'u64 shl 52):
    let be = ulpE + 1075
    if be >= 2047: return s or expMask
    return s or (uint64(be) shl 52) or (m and fracMask)
  s or m

func roundBits128*(neg: bool; hi, lo: uint64; sticky: bool; e: int): uint64 =
  if hi == 0: return roundBits(neg, lo, sticky, e)
  let s = bitLen64(hi)
  if s == 64:
    return roundBits(neg, hi, sticky or lo != 0, e + 64)
  let q = (hi shl (64 - s)) or (lo shr s)
  let st = sticky or (lo and ((1'u64 shl s) - 1)) != 0
  roundBits(neg, q, st, e + s)

func u64ToFloat(neg: bool; m: uint64): float64 {.inline.} =
  if m == 0: signedZero(neg) else: fromBits(roundBits(neg, m, false, 0))

func mul64(a, b: uint64): tuple[hi, lo: uint64] {.inline.} =
  let a0 = a and M32
  let a1 = a shr 32
  let b0 = b and M32
  let b1 = b shr 32
  let p00 = a0 * b0
  let p01 = a0 * b1
  let p10 = a1 * b0
  let p11 = a1 * b1
  let mid = (p00 shr 32) + (p01 and M32) + (p10 and M32)
  result.lo = (p00 and M32) or (mid shl 32)
  result.hi = p11 + (p01 shr 32) + (p10 shr 32) + (mid shr 32)

func shl128(x: uint64; k: int): tuple[hi, lo: uint64] {.inline.} =
  if k == 0: (0'u64, x)
  elif k < 64: (x shr (64 - k), x shl k)
  else: (x shl (k - 64), 0'u64)

func trim(a: var seq[uint32]) =
  var n = a.len
  while n > 0 and a[n - 1] == 0: dec n
  a.setLen(n)

func magU(x: uint64): seq[uint32] =
  if x == 0: @[]
  elif x <= M32: @[lo32(x)]
  else: @[lo32(x), lo32(x shr 32)]

func bitLenMag(a: seq[uint32]): int =
  if a.len == 0: 0
  else: (a.len - 1) * 32 + (32 - countLeadingZeroBits(a[a.len - 1]))

func cmpMag(a, b: seq[uint32]): int =
  if a.len != b.len: return (if a.len < b.len: -1 else: 1)
  for i in countdown(a.len - 1, 0):
    if a[i] != b[i]: return (if a[i] < b[i]: -1 else: 1)
  0

func addMag(a, b: seq[uint32]): seq[uint32] =
  let n = max(a.len, b.len)
  result = newSeq[uint32](n + 1)
  var c = 0'u64
  for i in 0 ..< n:
    var s = c
    if i < a.len: s += uint64(a[i])
    if i < b.len: s += uint64(b[i])
    result[i] = lo32(s)
    c = s shr 32
  result[n] = lo32(c)
  trim(result)

func subMag(a, b: seq[uint32]): seq[uint32] =
  result = newSeq[uint32](a.len)
  var borrow = 0'u64
  for i in 0 ..< a.len:
    let bi = (if i < b.len: uint64(b[i]) else: 0'u64) + borrow
    let ai = uint64(a[i])
    if ai >= bi:
      result[i] = lo32(ai - bi)
      borrow = 0
    else:
      result[i] = lo32(ai + B32 - bi)
      borrow = 1
  trim(result)

func mulMag(a, b: seq[uint32]): seq[uint32] =
  if a.len == 0 or b.len == 0: return @[]
  result = newSeq[uint32](a.len + b.len)
  for i in 0 ..< a.len:
    let ai = uint64(a[i])
    if ai == 0: continue
    var c = 0'u64
    for j in 0 ..< b.len:
      let t = ai * uint64(b[j]) + uint64(result[i + j]) + c
      result[i + j] = lo32(t)
      c = t shr 32
    result[i + b.len] = lo32(c)
  trim(result)

func divSmall(a: seq[uint32]; d: uint32): tuple[q: seq[uint32], r: uint32] =
  var q = newSeq[uint32](a.len)
  var r = 0'u64
  let dd = uint64(d)
  for i in countdown(a.len - 1, 0):
    let cur = (r shl 32) or uint64(a[i])
    q[i] = lo32(cur div dd)
    r = cur mod dd
  trim(q)
  (q, lo32(r))

func shlMag(a: seq[uint32]; n: int): seq[uint32] =
  if a.len == 0: return @[]
  let w = n div 32
  let b = n mod 32
  result = newSeq[uint32](a.len + w + 1)
  if b == 0:
    for i in 0 ..< a.len: result[i + w] = a[i]
  else:
    var carry = 0'u32
    for i in 0 ..< a.len:
      let x = uint64(a[i]) shl b
      result[i + w] = lo32(x) or carry
      carry = lo32(x shr 32)
    result[a.len + w] = carry
  trim(result)

func shrMag(a: seq[uint32]; n: int): seq[uint32] =
  let w = n div 32
  let b = n mod 32
  if w >= a.len: return @[]
  result = newSeq[uint32](a.len - w)
  if b == 0:
    for i in 0 ..< result.len: result[i] = a[i + w]
  else:
    for i in 0 ..< result.len:
      var x = uint64(a[i + w]) shr b
      if i + w + 1 < a.len: x = x or (uint64(a[i + w + 1]) shl (32 - b))
      result[i] = lo32(x)
  trim(result)

func lowBitsNonzero(a: seq[uint32]; n: int): bool =
  let w = n div 32
  let b = n mod 32
  for i in 0 ..< min(w, a.len):
    if a[i] != 0: return true
  if b > 0 and w < a.len:
    if (uint64(a[w]) and ((1'u64 shl b) - 1)) != 0: return true
  false

func magToU64(a: seq[uint32]): uint64 =
  for i in countdown(a.len - 1, 0): result = (result shl 32) or uint64(a[i])

func divmodMag(u, v: seq[uint32]): tuple[q, r: seq[uint32]] =
  if v.len == 0: raise newException(DivByZeroDefect, "BigInt division by zero")
  if cmpMag(u, v) < 0: return (@[], u)
  if v.len == 1:
    let (q, r) = divSmall(u, v[0])
    return (q, (if r == 0: @[] else: @[r]))
  let n = v.len
  let m = u.len - n
  let s = countLeadingZeroBits(v[n - 1])
  var vn = newSeq[uint32](n)
  var un = newSeq[uint32](u.len + 1)
  if s == 0:
    for i in 0 ..< n: vn[i] = v[i]
    for i in 0 ..< u.len: un[i] = u[i]
  else:
    for i in countdown(n - 1, 1):
      vn[i] = lo32((uint64(v[i]) shl s) or (uint64(v[i - 1]) shr (32 - s)))
    vn[0] = lo32(uint64(v[0]) shl s)
    un[u.len] = lo32(uint64(u[u.len - 1]) shr (32 - s))
    for i in countdown(u.len - 1, 1):
      un[i] = lo32((uint64(u[i]) shl s) or (uint64(u[i - 1]) shr (32 - s)))
    un[0] = lo32(uint64(u[0]) shl s)
  var q = newSeq[uint32](m + 1)
  let vtop = uint64(vn[n - 1])
  let vsec = uint64(vn[n - 2])
  for j in countdown(m, 0):
    let num = (uint64(un[j + n]) shl 32) or uint64(un[j + n - 1])
    var qhat = num div vtop
    var rhat = num - qhat * vtop
    while qhat >= B32 or qhat * vsec > ((rhat shl 32) or uint64(un[j + n - 2])):
      dec qhat
      rhat += vtop
      if rhat >= B32: break
    var borrow = 0'u64
    var carry = 0'u64
    for i in 0 ..< n:
      let p = qhat * uint64(vn[i]) + carry
      carry = p shr 32
      let sub = (p and M32) + borrow
      let cur = uint64(un[i + j])
      if cur >= sub:
        un[i + j] = lo32(cur - sub)
        borrow = 0
      else:
        un[i + j] = lo32(cur + B32 - sub)
        borrow = 1
    let sub = carry + borrow
    let cur = uint64(un[j + n])
    if cur >= sub:
      un[j + n] = lo32(cur - sub)
    else:
      un[j + n] = lo32(cur + B32 - sub)
      dec qhat
      var c = 0'u64
      for i in 0 ..< n:
        let t = uint64(un[i + j]) + uint64(vn[i]) + c
        un[i + j] = lo32(t)
        c = t shr 32
      un[j + n] = lo32(uint64(un[j + n]) + c)
    q[j] = lo32(qhat)
  var r = newSeq[uint32](n)
  if s == 0:
    for i in 0 ..< n: r[i] = un[i]
  else:
    for i in 0 ..< n:
      r[i] = lo32((uint64(un[i]) shr s) or (uint64(un[i + 1]) shl (32 - s)))
  trim(q)
  trim(r)
  (q, r)

func powMagU(b: uint64; e: uint64): seq[uint32] =
  result = @[1'u32]
  var base = magU(b)
  var e = e
  while e > 0:
    if (e and 1) == 1: result = mulMag(result, base)
    e = e shr 1
    if e > 0: base = mulMag(base, base)

func topBits(a: seq[uint32]): tuple[q: uint64, sticky: bool, e: int] =
  let n = bitLenMag(a)
  if n <= 64: return (magToU64(a), false, 0)
  let s = n - 64
  (magToU64(shrMag(a, s)), lowBitsNonzero(a, s), s)

func makeBig(neg: bool; mag: sink seq[uint32]): BigInt {.inline.} =
  BigInt(neg: neg and mag.len > 0, mag: mag)

func toBig*(x: int64): BigInt = makeBig(x < 0, magU(uabs(x)))
func fromU128*(hi, lo: uint64; neg = false): BigInt =
  var m = @[uint32(lo and 0xFFFF_FFFF'u64), uint32(lo shr 32), uint32(hi and 0xFFFF_FFFF'u64), uint32(hi shr 32)]
  while m.len > 0 and m[^1] == 0: m.setLen(m.len - 1)
  makeBig(neg and m.len > 0, m)
func low128*(x: BigInt): tuple[hi, lo: uint64] =
  var w: array[4, uint64]
  for i in 0 ..< min(4, x.mag.len): w[i] = uint64(x.mag[i])
  ((w[3] shl 32) or w[2], (w[1] shl 32) or w[0])
func toBigU*(x: uint64): BigInt = makeBig(false, magU(x))

func isZero*(x: BigInt): bool {.inline.} = x.mag.len == 0
func isNeg*(x: BigInt): bool {.inline.} = x.neg
func sign*(x: BigInt): int =
  if x.mag.len == 0: 0 elif x.neg: -1 else: 1
func bitLen*(x: BigInt): int = bitLenMag(x.mag)

func trailingZeros*(x: BigInt): int =
  for i, limb in x.mag:
    if limb != 0: return i * 32 + countTrailingZeroBits(limb)
  0

func `-`*(x: BigInt): BigInt = makeBig(not x.neg, x.mag)
func abs*(x: BigInt): BigInt = makeBig(false, x.mag)

func cmp*(a, b: BigInt): int =
  if a.neg != b.neg: return (if a.neg: -1 else: 1)
  let c = cmpMag(a.mag, b.mag)
  if a.neg: -c else: c

func `==`*(a, b: BigInt): bool = a.neg == b.neg and cmpMag(a.mag, b.mag) == 0
func `<`*(a, b: BigInt): bool = cmp(a, b) < 0
func `<=`*(a, b: BigInt): bool = cmp(a, b) <= 0

func addSigned(an: bool; am: seq[uint32]; bn: bool; bm: seq[uint32]): BigInt =
  if an == bn: return makeBig(an, addMag(am, bm))
  let c = cmpMag(am, bm)
  if c == 0: BigInt()
  elif c > 0: makeBig(an, subMag(am, bm))
  else: makeBig(bn, subMag(bm, am))

func `+`*(a, b: BigInt): BigInt = addSigned(a.neg, a.mag, b.neg, b.mag)
func `-`*(a, b: BigInt): BigInt = addSigned(a.neg, a.mag, not b.neg, b.mag)
func `*`*(a, b: BigInt): BigInt = makeBig(a.neg xor b.neg, mulMag(a.mag, b.mag))

func pow*(x: BigInt; e: int): BigInt =
  if e < 0: raise newException(ValueError, "BigInt pow: negative exponent")
  result = toBig(1)
  var base = x
  var e = e
  while e > 0:
    if (e and 1) == 1: result = result * base
    e = e shr 1
    if e > 0: base = base * base

func divmod*(a, b: BigInt): tuple[q, r: BigInt] =
  let (q, r) = divmodMag(a.mag, b.mag)
  (makeBig(a.neg xor b.neg, q), makeBig(a.neg, r))

func floorDivMod*(a, b: BigInt): tuple[q, r: BigInt] =
  var (q, r) = divmod(a, b)
  if not r.isZero and r.neg != b.neg:
    q = q - toBig(1)
    r = r + b
  (q, r)

func shrFloor(x: BigInt; n: int): BigInt =
  let m = shrMag(x.mag, n)
  if x.neg and lowBitsNonzero(x.mag, n):
    makeBig(true, addMag(m, @[1'u32]))
  else:
    makeBig(x.neg, m)

func `shl`*(x: BigInt; n: int): BigInt =
  if n < 0: shrFloor(x, -n) else: makeBig(x.neg, shlMag(x.mag, n))

func `shr`*(x: BigInt; n: int): BigInt =
  if n < 0: makeBig(x.neg, shlMag(x.mag, -n)) else: shrFloor(x, n)

func fitsInt64*(x: BigInt): bool =
  let n = bitLenMag(x.mag)
  n <= 63 or (x.neg and n == 64 and magToU64(x.mag) == twoP63u)

func toInt64*(x: BigInt): int64 =
  if not fitsInt64(x): raise newException(ValueError, "BigInt does not fit int64")
  let m = magToU64(x.mag)
  if x.neg: cast[int64](0'u64 - m) else: cast[int64](m)

func `$`*(x: BigInt): string =
  if x.mag.len == 0: return "0"
  var parts: seq[uint32]
  var m = x.mag
  while m.len > 0:
    let (q, r) = divSmall(m, 1_000_000_000'u32)
    parts.add r
    m = q
  result = if x.neg: "-" else: ""
  result.add $parts[^1]
  for i in countdown(parts.len - 2, 0):
    let s = $parts[i]
    for _ in s.len ..< 9: result.add '0'
    result.add s

func parseBigInt*(s: string): BigInt =
  var i = 0
  var neg = false
  if i < s.len and (s[i] == '-' or s[i] == '+'):
    neg = s[i] == '-'
    inc i
  if i >= s.len: raise newException(ValueError, "parseBigInt: no digits")
  var mag: seq[uint32]
  while i < s.len:
    var chunk = 0'u64
    var mult = 1'u64
    var k = 0
    while i < s.len and k < 9:
      let c = s[i]
      if c < '0' or c > '9':
        raise newException(ValueError, "parseBigInt: bad digit")
      chunk = chunk * 10 + uint64(ord(c) - ord('0'))
      mult *= 10
      inc i
      inc k
    var carry = chunk
    for j in 0 ..< mag.len:
      let t = uint64(mag[j]) * mult + carry
      mag[j] = lo32(t)
      carry = t shr 32
    while carry > 0:
      mag.add lo32(carry)
      carry = carry shr 32
  trim(mag)
  makeBig(neg, mag)

func toFloatScaled*(x: BigInt; exp2: int): float64 =
  if x.mag.len == 0: return 0.0
  let n = bitLenMag(x.mag)
  if exp2 > 1100 - n: return signedInf(x.neg)
  if exp2 < -1200 - n: return signedZero(x.neg)
  let (q, st, s) = topBits(x.mag)
  fromBits(roundBits(x.neg, q, st, s + exp2))

func toFloat*(x: BigInt): float64 = toFloatScaled(x, 0)

func roundQuotient*(num, den: BigInt; exp2: int): float64 =
  if den.mag.len == 0:
    raise newException(DivByZeroDefect, "roundQuotient: zero denominator")
  if num.mag.len == 0: return 0.0
  let neg = num.neg xor den.neg
  let la = bitLenMag(num.mag)
  let lb = bitLenMag(den.mag)
  let t = la - lb
  if exp2 > 1030 - t: return signedInf(neg)
  if exp2 < -1080 - t: return signedZero(neg)
  let s = 63 - t
  let (q, r) =
    if s >= 0: divmodMag(shlMag(num.mag, s), den.mag)
    else: divmodMag(num.mag, shlMag(den.mag, -s))
  fromBits(roundBits(neg, magToU64(q), r.len > 0, exp2 - s))

func decompose*(x: float64): tuple[m: BigInt, e: int] =
  if not isFiniteF(x): raise newException(ValueError, "decompose: not finite")
  let (neg, m, e) = decompRaw(x)
  if m == 0: return (BigInt(), 0)
  let tz = countTrailingZeroBits(m)
  (makeBig(neg, magU(m shr tz)), e + tz)

func intToFloat*(a: int64): float64 {.inline.} =
  if fits53(a): float64(a)
  else: fromBits(roundBits(a < 0, uabs(a), false, 0))

func addII*(a, b: int64): NumResult {.inline.} =
  let r = cast[int64](cast[uint64](a) + cast[uint64](b))
  if ((a xor r) and (b xor r)) >= 0: return intRes(r)
  let lo = uabs(a) + uabs(b)
  let carry = (if lo < uabs(a): 1'u64 else: 0'u64)
  floatRes(fromBits(roundBits128(a < 0, carry, lo, false, 0)))

func subII*(a, b: int64): NumResult {.inline.} =
  let r = cast[int64](cast[uint64](a) - cast[uint64](b))
  if ((a xor b) and (a xor r)) >= 0: return intRes(r)
  let lo = uabs(a) + uabs(b)
  let carry = (if lo < uabs(a): 1'u64 else: 0'u64)
  floatRes(fromBits(roundBits128(a < 0, carry, lo, false, 0)))

func mulII*(a, b: int64): NumResult {.inline.} =
  const lim = 0x8000_0000'i64
  if a >= -lim and a <= lim and b >= -lim and b <= lim:
    return intRes(a * b)
  let neg = (a < 0) xor (b < 0)
  let (hi, lo) = mul64(uabs(a), uabs(b))
  if hi == 0:
    if not neg and lo <= uint64(high(int64)): return intRes(cast[int64](lo))
    if neg and lo <= twoP63u: return intRes(cast[int64](0'u64 - lo))
  floatRes(fromBits(roundBits128(neg, hi, lo, false, 0)))

func divII*(a, b: int64): float64 =
  if fits53(a) and fits53(b): return float64(a) / float64(b)
  if a == 0 or b == 0: return intToFloat(a) / intToFloat(b)
  roundQuotient(toBig(a), toBig(b), 0)

func floorModII*(a, b: int64): int64 =
  if b == -1: return 0
  result = a mod b
  if result != 0 and ((result < 0) != (b < 0)): result += b

func signedU(neg: bool; m: uint64): NumResult =
  if not neg and m <= uint64(high(int64)): intRes(cast[int64](m))
  elif neg and m <= twoP63u: intRes(cast[int64](0'u64 - m))
  else: floatRes(u64ToFloat(neg, m))

func ceilDiv(a, b: int): int {.inline.} = (a + b - 1) div b

func powII*(b, e: int64): NumResult =
  if e >= 0:
    if e == 0 or b == 1: return intRes(1)
    if b == 0: return intRes(0)
    if b == -1: return intRes(if (e and 1) == 0: 1 else: -1)
    let neg = b < 0 and (e and 1) == 1
    let bm = uabs(b)
    if e < 64:
      var p = 1'u64
      var ok = true
      for _ in 1 .. e:
        if (p or bm) <= M32:
          p = p * bm
        else:
          let (hi, lo) = mul64(p, bm)
          if hi != 0:
            ok = false
            break
          p = lo
      if ok:
        let r = signedU(neg, p)
        if r.isInt: return r
    let bl = bitLen64(bm)
    if e >= int64(ceilDiv(1024, bl - 1)): return floatRes(signedInf(neg))
    return floatRes(toFloatScaled(makeBig(neg, powMagU(bm, uint64(e))), 0))
  if b == 0: return NumResult(isInt: false, f: signedInf(false))
  let n = 0'u64 - cast[uint64](e)
  let odd = (n and 1) == 1
  if b == 1: return floatRes(1.0)
  if b == -1: return floatRes(if odd: -1.0 else: 1.0)
  let neg = b < 0 and odd
  let bm = uabs(b)
  let bl = bitLen64(bm)
  if n >= uint64(ceilDiv(1076, bl - 1)): return floatRes(signedZero(neg))
  var p = 1'u64
  var ok = true
  for _ in 1'u64 .. n:
    let (hi, lo) = mul64(p, bm)
    if hi != 0 or lo > twoP53u:
      ok = false
      break
    p = lo
  if ok: return floatRes((if neg: -1.0 else: 1.0) / float64(p))
  floatRes(roundQuotient(toBig(if neg: -1 else: 1),
                         makeBig(false, powMagU(bm, n)), 0))

func addSlow(aNeg: bool; aMag: uint64; b: float64): float64 {.noinline.} =
  if not isFiniteF(b): return b
  let (bn, bm, be) = decompRaw(b)
  if bm == 0: return u64ToFloat(aNeg, aMag)
  if be >= 66:
    return b
  if absBits(b) < toBits(1.0):
    if bn == aNeg: return fromBits(roundBits(aNeg, aMag, true, 0))
    return fromBits(roundBits(aNeg, aMag - 1, true, 0))
  let E = min(be, 0)
  let (ah, al) = shl128(aMag, -E)
  let (bh, bl) = shl128(bm, be - E)
  if aNeg == bn:
    let lo = al + bl
    let hi = ah + bh + (if lo < al: 1'u64 else: 0'u64)
    return fromBits(roundBits128(aNeg, hi, lo, false, E))
  if ah == bh and al == bl: return 0.0
  if ah > bh or (ah == bh and al > bl):
    let lo = al - bl
    let hi = ah - bh - (if al < bl: 1'u64 else: 0'u64)
    fromBits(roundBits128(aNeg, hi, lo, false, E))
  else:
    let lo = bl - al
    let hi = bh - ah - (if bl < al: 1'u64 else: 0'u64)
    fromBits(roundBits128(bn, hi, lo, false, E))

func addIF*(a: int64; b: float64): float64 {.inline.} =
  if fits53(a): float64(a) + b
  else: addSlow(a < 0, uabs(a), b)

func subIF*(a: int64; b: float64): float64 {.inline.} =
  if fits53(a): float64(a) - b
  else: addSlow(a < 0, uabs(a), -b)

func subFI*(a: float64; b: int64): float64 {.inline.} =
  if fits53(b): a - float64(b)
  else: addSlow(b > 0, uabs(b), a)

func mulSlow(a: int64; b: float64): float64 {.noinline.} =
  let aNeg = a < 0
  if isNaNF(b): return b
  let neg = aNeg xor signBitF(b)
  if isInfF(b): return signedInf(neg)
  let (_, bm, be) = decompRaw(b)
  if bm == 0: return signedZero(neg)
  let (hi, lo) = mul64(uabs(a), bm)
  fromBits(roundBits128(neg, hi, lo, false, be))

func mulIF*(a: int64; b: float64): float64 {.inline.} =
  if fits53(a): float64(a) * b
  else: mulSlow(a, b)

func divIFSlow(a: int64; b: float64): float64 {.noinline.} =
  if isNaNF(b): return b
  let neg = (a < 0) xor signBitF(b)
  if isInfF(b): return signedZero(neg)
  let (_, bm, be) = decompRaw(b)
  if bm == 0: return signedInf(neg)
  roundQuotient(toBig(a), makeBig(signBitF(b), magU(bm)), -be)

func divIF*(a: int64; b: float64): float64 {.inline.} =
  if fits53(a): float64(a) / b
  else: divIFSlow(a, b)

func divFISlow(a: float64; b: int64): float64 {.noinline.} =
  if isNaNF(a): return a
  let neg = signBitF(a) xor (b < 0)
  if isInfF(a): return signedInf(neg)
  let (an, am, ae) = decompRaw(a)
  if am == 0: return signedZero(neg)
  roundQuotient(makeBig(an, magU(am)), toBig(b), ae)

func divFI*(a: float64; b: int64): float64 {.inline.} =
  if fits53(b): a / float64(b)
  else: divFISlow(a, b)

func cmpIF*(a: int64; b: float64): int =
  if isNaNF(b): return 2
  if fits53(a):
    let fa = float64(a)
    return (if fa < b: -1 elif fa > b: 1 else: 0)
  if b >= twoP63f: return -1
  if b < -twoP63f: return 1
  let ti = int64(b)
  if a < ti: -1 elif a > ti: 1 else: 0

func floorModFF*(a, b: float64): float64 =
  if isNaNF(a): return a
  if isNaNF(b): return b
  if isInfF(a) or absBits(b) == 0: return nanF()
  if isInfF(b):
    if absBits(a) == 0: return signedZero(signBitF(b))
    if signBitF(a) != signBitF(b): return b
    return a
  let (an, am, ae) = decompRaw(a)
  let (bn, bm, be) = decompRaw(b)
  if am == 0: return signedZero(bn)
  var rf: float64
  if absBits(a) < absBits(b):
    rf = a
  else:
    var x = am mod bm
    var d = ae - be
    while d > 0:
      let k = min(d, 11)
      x = (x shl k) mod bm
      d -= k
    if x == 0: return signedZero(bn)
    rf = fromBits(roundBits(an, x, false, be))
  if an != bn: rf = rf + b
  rf

func floorModIF*(a: int64; b: float64): float64 =
  if isNaNF(b): return b
  if absBits(b) == 0: return nanF()
  if fits53(a): return floorModFF(float64(a), b)
  let aNeg = a < 0
  let aMag = uabs(a)
  let bn = signBitF(b)
  if isInfF(b):
    return (if aNeg != bn: b else: intToFloat(a))
  let (_, bm, be) = decompRaw(b)
  if be < 0:
    var x = aMag mod bm
    var d = -be
    while d > 0:
      let k = min(d, 11)
      x = (x shl k) mod bm
      d -= k
    if x == 0: return signedZero(bn)
    if aNeg == bn: return fromBits(roundBits(aNeg, x, false, be))
    return fromBits(roundBits(bn, bm - x, false, be))
  if bitLen64(bm) + be <= 64:
    let bb = bm shl be
    let x = aMag mod bb
    if x == 0: return signedZero(bn)
    if aNeg == bn: return u64ToFloat(aNeg, x)
    return u64ToFloat(bn, bb - x)
  if aNeg == bn: intToFloat(a)
  else: addSlow(aNeg, aMag, b)

func floorModFI*(a: float64; b: int64): float64 =
  if isNaNF(a): return a
  if isInfF(a) or b == 0: return nanF()
  if fits53(b): return floorModFF(a, float64(b))
  let bNeg = b < 0
  let bMag = uabs(b)
  let (an, am, ae) = decompRaw(a)
  if am == 0: return signedZero(bNeg)
  let absA = fromBits(absBits(a))
  let less =
    if absA < twoP53f: true
    elif absA >= twoP64f: false
    else: (am shl ae) < bMag
  if less:
    if an == bNeg: return a
    return addSlow(bNeg, bMag, a)
  let k = 64 - bitLen64(bMag - 1)
  var x = am mod bMag
  var d = ae
  while d > 0:
    let c = min(d, k)
    x = (x shl c) mod bMag
    d -= c
  if x == 0: return signedZero(bNeg)
  if an == bNeg: u64ToFloat(an, x)
  else: u64ToFloat(bNeg, bMag - x)

func computeFactBits(): array[171, uint64] =
  var f = @[1'u32]
  for n in 1 .. 170:
    f = mulMag(f, @[uint32(n)])
    let (q, st, s) = topBits(f)
    result[n] = roundBits(false, q, st, s)

const factBits = computeFactBits()

const factInts: array[21, int64] = [
  1'i64, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800,
  479001600, 6227020800, 87178291200, 1307674368000, 20922789888000,
  355687428096000, 6402373705728000, 121645100408832000,
  2432902008176640000]

func factorialN*(n: int64): NumResult =
  if n < 0: return floatRes(nanF())
  if n <= 20: return intRes(factInts[n])
  if n >= 171: return floatRes(signedInf(false))
  floatRes(fromBits(factBits[n]))
