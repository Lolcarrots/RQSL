type
  QuadFail = object of CatchableError
  QuadUnbounded = object of CatchableError
  IEnd = object
    inf: int
    c: Cst
    name: string
  TS = seq[Iv]
  QSt = object
    n, w: int
    consts: Table[pointer, Iv]

proc qfail() {.noreturn.} = raise newException(QuadFail, "")

var quadWhere {.threadvar.}: string
var quadVar {.threadvar.}: string

proc qUndefined(what: string; X: Iv) {.noreturn.} =
  fail("The integral is not defined: " & what & " for " & quadVar & " from about " &
       $toFloatScaled(X.lo.m, X.lo.e) & " to " & $toFloatScaled(X.hi.m, X.hi.e) & " (" & quadWhere & ").")

proc tsC(c: Iv; n: int): TS =
  result = newSeq[Iv](n + 1)
  result[0] = c
  for k in 1 .. n: result[k] = ivI(0)

proc tsVar(x: Iv; n: int): TS =
  result = tsC(x, n)
  if n >= 1: result[1] = ivI(1)

proc tsAdd(a, b: TS; w: int): TS =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivAdd(a[k], b[k], w)

proc tsSub(a, b: TS; w: int): TS =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivSub(a[k], b[k], w)

proc tsNeg(a: TS): TS =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivNeg(a[k])

proc tsScale(a: TS; c: Iv; w: int): TS =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivMul(a[k], c, w)

proc tsMul(a, b: TS; w: int): TS =
  let n = a.len - 1
  result = newSeq[Iv](n + 1)
  for k in 0 .. n:
    var s = ivI(0)
    for j in 0 .. k: s = ivAdd(s, ivMul(a[j], b[k - j], w), w)
    result[k] = s

proc tsDiv(a, b: TS; w: int): TS =
  if contains0(b[0]): qfail()
  let n = a.len - 1
  result = newSeq[Iv](n + 1)
  for k in 0 .. n:
    var s = a[k]
    for j in 0 ..< k: s = ivSub(s, ivMul(result[j], b[k - j], w), w)
    result[k] = ivDiv(s, b[0], w)

proc tsExp(a: TS; w: int): TS =
  let n = a.len - 1
  result = newSeq[Iv](n + 1)
  result[0] = ivExp(a[0], w)
  for k in 1 .. n:
    var s = ivI(0)
    for j in 1 .. k: s = ivAdd(s, ivMul(ivMul(ivI(int64(j)), a[j], w), result[k - j], w), w)
    result[k] = ivDivInt(s, int64(k), w)

proc tsLn(a: TS; w: int): TS =
  let n = a.len - 1
  result = newSeq[Iv](n + 1)
  result[0] = ivLn(a[0], w)
  for k in 1 .. n:
    var s = ivI(0)
    for j in 1 ..< k: s = ivAdd(s, ivMul(ivMul(ivI(int64(j)), result[j], w), a[k - j], w), w)
    result[k] = ivDiv(ivSub(a[k], ivDivInt(s, int64(k), w), w), a[0], w)

proc tsSinCos(a: TS; w: int): (TS, TS) =
  let n = a.len - 1
  var s = newSeq[Iv](n + 1)
  var c = newSeq[Iv](n + 1)
  s[0] = ivSin(a[0], w)
  c[0] = ivCos(a[0], w)
  for k in 1 .. n:
    var ss = ivI(0)
    var cc = ivI(0)
    for j in 1 .. k:
      let ja = ivMul(ivI(int64(j)), a[j], w)
      ss = ivAdd(ss, ivMul(ja, c[k - j], w), w)
      cc = ivAdd(cc, ivMul(ja, s[k - j], w), w)
    s[k] = ivDivInt(ss, int64(k), w)
    c[k] = ivNeg(ivDivInt(cc, int64(k), w))
  (s, c)

proc tsSinhCosh(a: TS; w: int): (TS, TS) =
  let n = a.len - 1
  var s = newSeq[Iv](n + 1)
  var c = newSeq[Iv](n + 1)
  let e = ivExp(a[0], w)
  let ei = ivDiv(ivI(1), e, w)
  s[0] = ivScale2(ivSub(e, ei, w), -1)
  c[0] = ivScale2(ivAdd(e, ei, w), -1)
  for k in 1 .. n:
    var ss = ivI(0)
    var cc = ivI(0)
    for j in 1 .. k:
      let ja = ivMul(ivI(int64(j)), a[j], w)
      ss = ivAdd(ss, ivMul(ja, c[k - j], w), w)
      cc = ivAdd(cc, ivMul(ja, s[k - j], w), w)
    s[k] = ivDivInt(ss, int64(k), w)
    c[k] = ivDivInt(cc, int64(k), w)
  (s, c)

proc tsDeriv(a: TS): TS =
  let n = a.len - 1
  result = newSeq[Iv](n + 1)
  for k in 0 ..< n: result[k] = ivMul(ivI(int64(k + 1)), a[k + 1], 64)
  result[n] = ivI(0)

proc tsIntegrate(d: TS; c0: Iv; w: int): TS =
  let n = d.len - 1
  result = newSeq[Iv](n + 1)
  result[0] = c0
  for k in 1 .. n: result[k] = ivDivInt(d[k - 1], int64(k), w)

proc tsAtan(a: TS; w: int): TS =
  let one = tsC(ivI(1), a.len - 1)
  tsIntegrate(tsDiv(tsDeriv(a), tsAdd(one, tsMul(a, a, w), w), w), ivAtan(a[0], w), w)

proc ivAsin(z: Iv; w: int): Iv =
  ivAtan(ivDiv(z, ivSqrt(ivSub(ivI(1), ivMul(z, z, w), w), w), w), w)

proc tsPowInt(a: TS; q: int64; w: int): TS =
  if q == 0: return tsC(ivI(1), a.len - 1)
  if q < 0: return tsDiv(tsC(ivI(1), a.len - 1), tsPowInt(a, -q, w), w)
  var r = tsC(ivI(1), a.len - 1)
  var b = a
  var e = q
  while e > 0:
    if (e and 1) == 1: r = tsMul(r, b, w)
    e = e shr 1
    if e > 0: b = tsMul(b, b, w)
  r

proc qSign(r: Iv): int =
  if r.lo.sgn > 0: 1 elif r.hi.sgn < 0: -1 else: 0

var cutIn {.threadvar.}: Iv
var cutAt {.threadvar.}: Rat
var hasCut {.threadvar.}: bool
var endLo {.threadvar.}: Rat
var endHi {.threadvar.}: Rat
var hasEndLo {.threadvar.}: bool
var hasEndHi {.threadvar.}: bool

proc affineOf(x: Lx; slope, icept: var Rat): bool =
  case x.kind
  of lxVar:
    if x.vi != 0: return false
    slope = ri(1)
    icept = ri(0)
    true
  of lxConst:
    if not x.c.isRat: return false
    slope = ri(0)
    icept = x.c.ratOf
    true
  of lxAdd, lxSub, lxMul, lxDiv:
    var s0, i0, s1, i1: Rat
    if not affineOf(x.k[0], s0, i0) or not affineOf(x.k[1], s1, i1): return false
    case x.kind
    of lxAdd:
      slope = s0 + s1
      icept = i0 + i1
    of lxSub:
      slope = s0 - s1
      icept = i0 - i1
    of lxMul:
      if s0.num.isZero:
        slope = i0 * s1
        icept = i0 * i1
      elif s1.num.isZero:
        slope = s0 * i1
        icept = i0 * i1
      else: return false
    else:
      if not s1.num.isZero or i1.num.isZero: return false
      slope = s0 / i1
      icept = i0 / i1
    true
  of lxNeg:
    var s0, i0: Rat
    if not affineOf(x.k[0], s0, i0): return false
    slope = ri(0) - s0
    icept = ri(0) - i0
    true
  else: false

proc ratIv(q: Rat; w: int): Iv =
  let tz = trailingZeros(q.den)
  if q.den == (toBig(1) shl tz): return iv(norm(Dy(m: q.num, e: -tz)))
  ivDiv(iv(dyB(q.num)), iv(dyB(q.den)), w)

proc jumpAt(l, r: Lx; k: Rat; t: var Rat): bool =
  if l.isNil: return false
  var s0, i0: Rat
  if not affineOf(l, s0, i0): return false
  if not r.isNil:
    var s1, i1: Rat
    if not affineOf(r, s1, i1): return false
    s0 = s0 - s1
    i0 = i0 - i1
  if s0.num.isZero: return false
  t = (k - i0) / s0
  true

proc atEnd(l, r: Lx; k: Rat): bool =
  var t: Rat
  if not jumpAt(l, r, k, t): return false
  (hasEndLo and t == endLo) or (hasEndHi and t == endHi)

proc noteCut(l, r: Lx; k: Rat) =
  if hasCut: return
  var t: Rat
  if not jumpAt(l, r, k, t): return
  let ti = ratIv(t, 64)
  if cmpDy(cutIn.lo, ti.lo) < 0 and cmpDy(ti.hi, cutIn.hi) < 0:
    cutAt = t
    hasCut = true

proc nonzeroSeries(a: TS): bool =
  for c in a:
    if c.lo.sgn > 0 or c.hi.sgn < 0: return true
  false

proc constIv(c: Lx; st: var QSt): Iv =
  let key = cast[pointer](c)
  if key in st.consts: return st.consts[key]
  result = evalCst(c.c, st.w)
  st.consts[key] = result

proc evTS(x: Lx; st: var QSt; pt, rg: TS; X: Iv): (TS, TS)

proc condOn(c: Lc; st: var QSt; pt, rg: TS; X: Iv): bool =
  case c.kind
  of lcConst: c.truth
  of lcNot: not condOn(c.a, st, pt, rg, X)
  of lcAnd: condOn(c.a, st, pt, rg, X) and condOn(c.b, st, pt, rg, X)
  of lcOr: condOn(c.a, st, pt, rg, X) or condOn(c.b, st, pt, rg, X)
  of lcXor: condOn(c.a, st, pt, rg, X) xor condOn(c.b, st, pt, rg, X)
  of lcRel:
    let (lp, lr) = evTS(c.l, st, pt, rg, X)
    let (rp, rr) = evTS(c.r, st, pt, rg, X)
    let d = ivSub(lr[0], rr[0], st.w)
    let dp = tsSub(lp, rp, st.w)
    var s = qSign(d)
    let isZero = d.lo.isZero and d.hi.isZero
    let fewZeros = s != 0 or (not isZero and nonzeroSeries(dp))
    if c.rop in {roEq, roNe} and (isZero or fewZeros):
      return (c.rop == roEq) == isZero
    if s == 0 and fewZeros:
      if d.lo.sgn >= 0: s = 1
      elif d.hi.sgn <= 0: s = -1
    if s == 0 and not isZero and atEnd(c.l, c.r, ri(0)):
      s = qSign(dp[0])
    if s == 0 and not isZero:
      noteCut(c.l, c.r, ri(0))
      qfail()
    case c.rop
    of roLt, roGe:
      let lt = s < 0
      (if c.rop == roLt: lt else: not lt)
    of roGt, roLe:
      let gt = s > 0
      (if c.rop == roGt: gt else: not gt)
    else: qfail()

proc boundsTooWide(bits: int): string =
  "the bounds found for it, worked out to " & $bits & " bits, still allow more than one f64"

proc stepOf(d: Dy; kind: int): BigInt =
  case kind
  of 0: floorDivMod(d.m, toBig(1) shl max(0, -d.e)).q shl max(0, d.e)
  of 1:
    let q = floorDivMod(-d.m, toBig(1) shl max(0, -d.e)).q shl max(0, d.e)
    -q
  else:
    let neg = d.sgn < 0
    let ad = if neg: -d else: d
    let s = addExact(ad, Dy(m: toBig(1), e: -1))
    let f = floorDivMod(s.m, toBig(1) shl max(0, -s.e)).q shl max(0, s.e)
    if neg: -f else: f

proc floorTS(a, b: TS; kind: int; st: QSt; arg: Lx): (TS, TS) =
  let r = b[0]
  let lo = stepOf(r.lo, kind)
  let hi = stepOf(r.hi, kind)
  proc whole(d: Dy): bool = d.m.isZero or d.e >= 0 or trailingZeros(d.m) >= -d.e
  proc halfOdd(d: Dy): bool =
    let n = norm(d)
    n.e == -1
  var val: BigInt
  if lo == hi: val = lo
  elif kind == 0 and whole(r.hi) and hi == lo + toBig(1): val = lo
  elif kind == 1 and whole(r.lo) and hi == lo + toBig(1): val = hi
  elif kind == 2 and r.hi.sgn > 0 and halfOdd(r.hi) and hi == lo + toBig(1): val = lo
  elif kind == 2 and r.lo.sgn < 0 and halfOdd(r.lo) and hi == lo + toBig(1): val = hi
  else:
    proc stepAt(v: BigInt): Rat =
      case kind
      of 0: rat(v + toBig(1), toBig(1))
      of 1: rat(v, toBig(1))
      else: rat(v * toBig(2) + toBig(1), toBig(2))
    if hi == lo + toBig(1) and atEnd(arg, nil, stepAt(lo)):
      let m0 = stepOf(a[0].lo, kind)
      if m0 == stepOf(a[0].hi, kind):
        let c = iv(dyB(m0))
        return (tsC(c, st.n), tsC(c, st.n))
    noteCut(arg, nil, stepAt(lo))
    noteCut(arg, nil, stepAt(lo + toBig(1)))
    qfail()
  let c = iv(dyB(val))
  (tsC(c, st.n), tsC(c, st.n))

proc evTS(x: Lx; st: var QSt; pt, rg: TS; X: Iv): (TS, TS) =
  let w = st.w
  let n = st.n
  template sub(i: int): (TS, TS) = evTS(x.k[i], st, pt, rg, X)
  case x.kind
  of lxVar:
    if x.vi != 0: cannotWorkOut("an integral inside a derivative")
    (pt, rg)
  of lxConst:
    let c = constIv(x, st)
    (tsC(c, n), tsC(c, n))
  of lxAdd:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (tsAdd(a, c, w), tsAdd(b, d, w))
  of lxSub:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (tsSub(a, c, w), tsSub(b, d, w))
  of lxMul:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (tsMul(a, c, w), tsMul(b, d, w))
  of lxDiv:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    if d[0].lo.isZero and d[0].hi.isZero: qUndefined("it divides by 0", X)
    (tsDiv(a, c, w), tsDiv(b, d, w))
  of lxNeg:
    let (a, b) = sub(0)
    (tsNeg(a), tsNeg(b))
  of lxPow:
    let (a, b) = sub(0)
    let e = x.k[1]
    if e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt and
       bitLen(e.c.ratOf.num) < 30:
      let q = e.c.ratOf.num.toInt64
      if q < 0 and b[0].lo.isZero and b[0].hi.isZero: qUndefined(zeroPower, X)
      return (tsPowInt(a, q, w), tsPowInt(b, q, w))
    let (c, d) = sub(1)
    let s = qSign(b[0])
    if s < 0: qUndefined(brokenPower, X)
    if s == 0: qfail()
    (tsExp(tsMul(c, tsLn(a, w), w), w), tsExp(tsMul(d, tsLn(b, w), w), w))
  of lxRoot:
    let (a, b) = sub(0)
    let s = qSign(b[0])
    let rn = x.rootN
    if s == 0: qfail()
    if s < 0 and rn mod 2 == 0: qUndefined(evenRoot, X)
    let inv = ivDiv(ivI(1), ivI(int64(rn)), w)
    if s > 0:
      return (tsExp(tsScale(tsLn(a, w), inv, w), w), tsExp(tsScale(tsLn(b, w), inv, w), w))
    (tsNeg(tsExp(tsScale(tsLn(tsNeg(a), w), inv, w), w)),
     tsNeg(tsExp(tsScale(tsLn(tsNeg(b), w), inv, w), w)))
  of lxAbs:
    let (a, b) = sub(0)
    if b[0].lo.sgn >= 0: (a, b)
    elif b[0].hi.sgn <= 0: (tsNeg(a), tsNeg(b))
    elif atEnd(x.k[0], nil, ri(0)) and qSign(a[0]) != 0:
      if qSign(a[0]) > 0: (a, b) else: (tsNeg(a), tsNeg(b))
    else:
      noteCut(x.k[0], nil, ri(0))
      qfail()
  of lxFloor, lxCeil, lxRound:
    let (a, b) = sub(0)
    floorTS(a, b, (if x.kind == lxFloor: 0 elif x.kind == lxCeil: 1 else: 2), st, x.k[0])
  of lxMin, lxMax:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    var dd = ivSub(b[0], d[0], w)
    if dd.lo.sgn < 0 and dd.hi.sgn > 0:
      let dm = ivSub(a[0], c[0], w)
      if atEnd(x.k[0], x.k[1], ri(0)) and qSign(dm) != 0:
        dd = dm
      else:
        noteCut(x.k[0], x.k[1], ri(0))
        qfail()
    let firstSmaller = dd.hi.sgn <= 0
    if (x.kind == lxMin) == firstSmaller: (a, b) else: (c, d)
  of lxMod:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    if d[0].lo.isZero and d[0].hi.isZero: qUndefined("a modulo by 0", X)
    let (qa, qb) = floorTS(tsDiv(a, c, w), tsDiv(b, d, w), 0, st, lx2(lxDiv, x.k[0], x.k[1]))
    (tsSub(a, tsMul(c, qa, w), w), tsSub(b, tsMul(d, qb, w), w))
  of lxFact, lxBinom:
    cannotWorkOut(changingFactorial)
  of lxCases:
    for i, c in x.conds:
      if condOn(c, st, pt, rg, X): return evTS(x.k[i], st, pt, rg, X)
    evTS(x.k[^1], st, pt, rg, X)
  of lxNone: qUndefined("it has no value (\\varnothing)", X)
  of lxFn:
    let (a, b) = sub(0)
    case x.fn
    of "sin", "cos", "tan", "cot", "sec", "csc":
      let (sa, ca) = tsSinCos(a, w)
      let (sb, cb) = tsSinCos(b, w)
      case x.fn
      of "sin": (sa, sb)
      of "cos": (ca, cb)
      of "tan":
        if cb[0].lo.isZero and cb[0].hi.isZero: qUndefined("\\tan is not defined", X)
        (tsDiv(sa, ca, w), tsDiv(sb, cb, w))
      of "cot":
        if sb[0].lo.isZero and sb[0].hi.isZero: qUndefined("\\cot is not defined", X)
        (tsDiv(ca, sa, w), tsDiv(cb, sb, w))
      of "sec": (tsDiv(tsC(ivI(1), n), ca, w), tsDiv(tsC(ivI(1), n), cb, w))
      else: (tsDiv(tsC(ivI(1), n), sa, w), tsDiv(tsC(ivI(1), n), sb, w))
    of "asin", "acos":
      let r = b[0]
      if cmpDy(r.lo, dy(1)) > 0 or cmpDy(r.hi, dy(-1)) < 0:
        qUndefined(farArc, X)
      if not (cmpDy(r.lo, dy(-1)) > 0 and cmpDy(r.hi, dy(1)) < 0): qfail()
      let half = ivDiv(ivI(-1), ivI(2), w)
      proc asinTS(t: TS): TS =
        let one = tsC(ivI(1), n)
        let root = tsExp(tsScale(tsLn(tsSub(one, tsMul(t, t, w), w), w), half, w), w)
        tsIntegrate(tsMul(tsDeriv(t), root, w), ivAsin(t[0], w), w)
      let (p1, p2) = (asinTS(a), asinTS(b))
      if x.fn == "asin": (p1, p2)
      else:
        let hp = tsC(ivScale2(piIv(w), -1), n)
        (tsSub(hp, p1, w), tsSub(hp, p2, w))
    of "atan": (tsAtan(a, w), tsAtan(b, w))
    of "exp": (tsExp(a, w), tsExp(b, w))
    of "ln":
      let s = qSign(b[0])
      if s < 0 or (b[0].lo.isZero and b[0].hi.isZero):
        qUndefined(lowLog, X)
      if s == 0: qfail()
      (tsLn(a, w), tsLn(b, w))
    of "sinh", "cosh", "tanh":
      let (sa, ca) = tsSinhCosh(a, w)
      let (sb, cb) = tsSinhCosh(b, w)
      case x.fn
      of "sinh": (sa, sb)
      of "cosh": (ca, cb)
      else: (tsDiv(sa, ca, w), tsDiv(sb, cb, w))
    else: cannotWorkOut("the function " & x.fn & " in an integral")

proc pieceIv(body: Lx; c, h, X: Iv; st: var QSt): Iv =
  let w = st.w
  let n = st.n
  let (pt, rg) = evTS(body, st, tsVar(c, n), tsVar(X, n), X)
  var s = ivI(0)
  var hp = h
  for k in 0 ..< n:
    if k mod 2 == 0:
      s = ivAdd(s, ivMul(pt[k], ivDivInt(ivScale2(hp, 1), int64(k + 1), w), w), w)
    hp = ivMul(hp, h, w)
  ivAdd(s, ivMul(rg[n], ivDivInt(ivScale2(hp, 1), int64(n + 1), w), w), w)

proc rangeIv(x: Lx; st: var QSt; X: Iv): Iv =
  let w = st.w
  template sub(i: int): Iv = rangeIv(x.k[i], st, X)
  case x.kind
  of lxVar: X
  of lxConst: constIv(x, st)
  of lxAdd: ivAdd(sub(0), sub(1), w)
  of lxSub: ivSub(sub(0), sub(1), w)
  of lxMul: ivMul(sub(0), sub(1), w)
  of lxDiv:
    let d = sub(1)
    if contains0(d): qfail()
    ivDiv(sub(0), d, w)
  of lxNeg: ivNeg(sub(0))
  of lxAbs:
    let a = sub(0)
    if a.lo.sgn >= 0: a
    elif a.hi.sgn <= 0: ivNeg(a)
    else: Iv(lo: dy(0), hi: ivAbsMax(a))
  of lxFloor, lxCeil, lxRound:
    let a = sub(0)
    let one = dy(1)
    Iv(lo: addExact(a.lo, -one), hi: addExact(a.hi, one))
  of lxMin, lxMax:
    let a = sub(0)
    let b = sub(1)
    if x.kind == lxMin: Iv(lo: (if a.lo < b.lo: a.lo else: b.lo), hi: (if a.hi < b.hi: a.hi else: b.hi))
    else: Iv(lo: (if b.lo < a.lo: a.lo else: b.lo), hi: (if b.hi < a.hi: a.hi else: b.hi))
  of lxFact, lxBinom:
    cannotWorkOut(changingFactorial)
  of lxCases:
    var r: Iv
    var any = false
    var none = false
    for i in 0 ..< x.k.len:
      if x.k[i].kind == lxNone:
        none = true
        continue
      let v = rangeIv(x.k[i], st, X)
      r = if any: ivHull(r, v) else: v
      any = true
    if not any: qfail()
    if none: Iv(lo: addExact(r.lo, dy(-1)), hi: addExact(r.hi, dy(1))) else: r
  of lxRoot, lxPow:
    let e = if x.kind == lxPow: x.k[1] else: nil
    let wholeExp = e != nil and e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt
    if wholeExp or (x.kind == lxPow and (e.kind != lxConst)):
      var st0 = QSt(n: 0, w: st.w)
      let (_, rg) = evTS(x, st0, tsC(X, 0), tsC(X, 0), X)
      return rg[0]
    var a = sub(0)
    let noise = Dy(m: toBig(-1), e: -(w - 16))
    if a.lo.sgn < 0:
      if x.kind == lxRoot and x.rootN mod 2 == 1:
        var st0 = QSt(n: 0, w: st.w)
        let (_, rg) = evTS(x, st0, tsC(X, 0), tsC(X, 0), X)
        return rg[0]
      if cmpDy(a.lo, noise) < 0: qfail()
      a = Iv(lo: dy(0), hi: a.hi)
    let q = if x.kind == lxRoot: ivDiv(ivI(1), ivI(int64(x.rootN)), w) else: constIv(e, st)
    if q.lo.sgn <= 0: qfail()
    proc powAt(d: Dy; up: bool): Dy =
      if d.isZero: return d
      let r = ivExp(ivMul(q, ivLn(iv(d), w), w), w)
      if up: r.hi else: r.lo
    Iv(lo: powAt(a.lo, false), hi: powAt(a.hi, true))
  of lxFn:
    if x.fn in ["asin", "acos"]:
      var a = sub(0)
      let noise = Dy(m: toBig(1), e: -(w - 16))
      if cmpDy(a.lo, addExact(dy(-1), -noise)) < 0 or cmpDy(a.hi, addExact(dy(1), noise)) > 0: qfail()
      proc clampEnd(d: Dy): Dy =
        if cmpDy(d, dy(-1)) < 0: dy(-1) elif cmpDy(d, dy(1)) > 0: dy(1) else: d
      a = Iv(lo: clampEnd(a.lo), hi: clampEnd(a.hi))
      proc asinAt(d: Dy; up: bool): Dy =
        if cmpDy(d, dy(1)) == 0 or cmpDy(d, dy(-1)) == 0:
          let hp = ivScale2(piIv(w), -1)
          let r = if d.sgn > 0: hp else: ivNeg(hp)
          return (if up: r.hi else: r.lo)
        let r = ivAsin(iv(d), w)
        if up: r.hi else: r.lo
      let r = Iv(lo: asinAt(a.lo, false), hi: asinAt(a.hi, true))
      if x.fn == "asin": return r
      return ivSub(ivScale2(piIv(w), -1), r, w)
    var st0 = QSt(n: 0, w: st.w)
    let (_, rg) = evTS(x, st0, tsC(X, 0), tsC(X, 0), X)
    rg[0]
  else:
    var st0 = QSt(n: 0, w: st.w)
    let (_, rg) = evTS(x, st0, tsC(X, 0), tsC(X, 0), X)
    rg[0]

type QPiece = object
  lo, hi: Iv
  depth: int
  enc: Iv
  unbounded: bool
  width: Dy
  hasCut: bool
  cut: Rat
  hasLoQ, hasHiQ: bool
  loQ, hiQ: Rat

proc `<`(a, b: QPiece): bool =
  if a.unbounded != b.unbounded: return a.unbounded
  let c = cmpDy(a.width, b.width)
  if c != 0: return c > 0
  cmpDy(a.lo.lo, b.lo.lo) < 0

proc enclosePiece(body: Lx; lo, hi: Iv; depth: int; st: var QSt; tbits, lenMag: int;
                  hasLoQ, hasHiQ: bool; loQ, hiQ: Rat): QPiece =
  let w = st.w
  let c = ivScale2(ivAdd(lo, hi, w), -1)
  let h = ivScale2(ivSub(hi, lo, w), -1)
  let X = Iv(lo: lo.lo, hi: hi.hi)
  result = QPiece(lo: lo, hi: hi, depth: depth, hasLoQ: hasLoQ, hasHiQ: hasHiQ, loQ: loQ, hiQ: hiQ)
  (hasEndLo, hasEndHi, endLo, endHi) = (hasLoQ, hasHiQ, loQ, hiQ)
  let full = st.n
  let hm = -mag(h.hi)
  var low = full
  if hm > 2:
    var need = (max(tbits, 0) + 24 + hm - 1) div hm + 2
    if need mod 2 == 1: inc need
    low = min(full, max(4, need))
  cutIn = Iv(lo: lo.hi, hi: hi.lo)
  hasCut = false
  var ok = true
  try:
    if low < full:
      st.n = low
      let e = pieceIv(body, c, h, X, st)
      st.n = full
      let wd = norm(addExact(e.hi, -e.lo))
      let big = max(mag(e.lo), mag(e.hi))
      if wd.isZero or mag(wd) <= -tbits + mag(h.hi) + 1 - lenMag - 1 or
         mag(wd) <= big - st.w + 12:
        result.enc = e
      else:
        result.enc = pieceIv(body, c, h, X, st)
    else:
      result.enc = pieceIv(body, c, h, X, st)
  except QuadFail, IvError:
    ok = false
  st.n = full
  if not ok:
    result.hasCut = hasCut
    result.cut = cutAt
    try:
      result.enc = ivMul(ivScale2(h, 1), rangeIv(body, st, X), w)
    except QuadFail, IvError:
      result.unbounded = true
      return
  result.width = norm(addExact(result.enc.hi, -result.enc.lo))

proc quadLevel(body: Lx; a, b: Iv; p: int; target0: Dy; hasAQ, hasBQ: bool; aQ, bQ: Rat): Iv =
  var st = QSt(n: (if p <= 96: 24 elif p <= 192: 40 elif p <= 384: 64 elif p <= 768: 120
                   elif p <= 1536: 200 else: 320),
               w: p + 32)
  let w = st.w
  var target = target0
  let maxDepth = p + 24
  var heap = initHeapQueue[QPiece]()
  var done: seq[QPiece]
  var finite = dy(0)
  var unbounded = 0
  proc note(q: QPiece; sign: int) =
    if q.unbounded: unbounded += sign
    elif sign > 0: finite = norm(addExact(finite, q.width))
    else: finite = norm(addExact(finite, -q.width))
  let lenMag = mag(ivSub(b, a, w).hi)
  let first = enclosePiece(body, a, b, 0, st, -mag(target), lenMag, hasAQ, hasBQ, aQ, bQ)
  note(first, 1)
  heap.push first
  var pieces = 1
  while heap.len > 0 and (unbounded > 0 or cmpDy(finite, target) > 0):
    let q = heap.pop()
    if q.depth >= maxDepth:
      if q.unbounded:
        let x = toFloatScaled(q.lo.lo.m, q.lo.lo.e)
        raise newException(QuadUnbounded, "an improper integral: the body is not bounded near " &
                           quadVar & " = " & $x & " (" & quadWhere & ")")
      done.add q
      note(q, -1)
      target = norm(addExact(target, -q.width))
      if target.sgn <= 0: break
      continue
    note(q, -1)
    var c: Iv
    var cq: Rat
    var hasCq = false
    if q.hasCut:
      c = ratIv(q.cut, w)
      cq = q.cut
      hasCq = true
    else:
      c = ivScale2(ivAdd(q.lo, q.hi, w), -1)
      if q.hasLoQ and q.hasHiQ:
        cq = (q.loQ + q.hiQ) * rat(toBig(1), toBig(2))
        hasCq = true
    let tb = -mag(target)
    let l = enclosePiece(body, q.lo, c, q.depth + 1, st, tb, lenMag, q.hasLoQ, hasCq, q.loQ, cq)
    let r = enclosePiece(body, c, q.hi, q.depth + 1, st, tb, lenMag, hasCq, q.hasHiQ, cq, q.hiQ)
    note(l, 1)
    note(r, 1)
    heap.push l
    heap.push r
    pieces += 2
    if pieces > 40_000:
      undecided("working it out takes more pieces than are allowed")
  var all = done
  while heap.len > 0: all.add heap.pop()
  all.sort(proc (x, y: QPiece): int = cmpDy(x.lo.lo, y.lo.lo))
  result = ivI(0)
  for q in all:
    if q.unbounded:
      raise newException(QuadUnbounded, "an improper integral: the body is not bounded near " &
                         quadVar & " = " & $toFloatScaled(q.lo.lo.m, q.lo.lo.e) & " (" & quadWhere & ")")
    result = ivAdd(result, q.enc, w)

proc integralValue(rt: Runtime; n: Node; sc: Scope): Value
proc improperValue(body: Lx; a0, b0: IEnd): Value

proc lineIntegral(rt: Runtime; n: Node; sc: Scope): Value =
  let where = writtenOf(n)
  if n.kids.len == 3:
    fail("\\oint is around a closed path of a graph, \\oint_{(A \\looparrowleft B) \\in GRAPH} " &
         "BODY \\mathrm{d}x; between two numbers an integral is \\int_{" & writtenOf(n.kids[0]) & "}^{" &
         writtenOf(n.kids[1]) & "} BODY \\mathrm{d}x: " & where & ".")
  if n.kids.len != 4:
    fail("\\oint is around a closed path of a graph, \\oint_{(A \\looparrowleft B) \\in GRAPH} " &
         "BODY \\mathrm{d}x: its subscript, " & writtenOf(n.kids[0]) &
         ", is not one (an integral between two numbers is \\int; " & where & ").")
  let (g, around) = rt.graphPath(n.kids[0], n.kids[1], n.kids[2], true, sc, "\\oint", " (" & where & ")")
  var total = qzero()
  let local = newScope(sc)
  for i, st in around:
    let node = g.nodeAt(st.frm)
    local.define(n.intVar, node.value)
    let f = rt.eval(n.kids[3], local)
    if f.kind notin {vkInt, vkFloat} or not finiteNum(f):
      fail("\\oint: its body at the node " & node.shown & " is " & kindText(f) &
           (if f.kind in {vkInt, vkFloat}: " (" & $f & ")" else: "") & ", not a finite number (" &
           where & ").")
    let w = g.edges[i].weight
    total = total + qOf(f) * qOf(w)
  qFloat(total)

proc multiValue(rt: Runtime; n: Node; sc: Scope): Value
proc regionValue(rt: Runtime; n: Node; sc: Scope): Value

proc evalIntegral(rt: Runtime; n: Node; sc: Scope): Value =
  if n.intForm == ifLine: return rt.lineIntegral(n, sc)
  if n.intMethod.len > 0: return rt.numericIntegral(n, sc)
  try:
    if n.intForm == ifRegion: return rt.regionValue(n, sc)
    let b = n.kids[2]
    if b != nil and b.kind == nIntegral and b.intForm == ifDefinite:
      return rt.multiValue(n, sc)
    rt.integralValue(n, sc)
  except LimitUndecided as e:
    fail("The integral cannot be decided: " & writtenOf(n) & ": " & e.msg & ".")

proc integralValue(rt: Runtime; n: Node; sc: Scope): Value =
  quadWhere = writtenOf(n)
  let v = n.intVar
  quadVar = v
  beginExact()
  defer: endExact()
  var body, la, lb: Lx
  proc infSign(n: Node): int =
    if n.kind == nSym and n.sym == "\\infty": return 1
    if n.kind == nNeg and n.kids.len == 1: return -infSign(n.kids[0])
    0
  let ia = infSign(n.kids[0])
  let ib = infSign(n.kids[1])
  try:
    if ia == 0: la = toLx(rt, n.kids[0], sc, LimEnv(v: ""))
    if ib == 0: lb = toLx(rt, n.kids[1], sc, LimEnv(v: ""))
    body = toLx(rt, n.kids[2], sc, LimEnv(v: v))
  except Unsupported as e:
    if e.msg.startsWith("\\infty inside"):
      cannotWorkOut("\\infty inside an integral's body (" & quadWhere & ")")
    reraise(e, e.msg.replace("inside a limit's body", "inside an integral's body").replace(
      "in a limit's body", "in an integral").replace(
      "in a limit", "in an integral").replace("a limit of ", "an integral of "))
  if ia != 0 or ib != 0:
    let ea = if ia != 0: IEnd(inf: ia) else: IEnd(c: cstOf(la, quadWhere), name: writtenOf(n.kids[0]))
    let eb = if ib != 0: IEnd(inf: ib) else: IEnd(c: cstOf(lb, quadWhere), name: writtenOf(n.kids[1]))
    return improperValue(body, ea, eb)
  let ca = cstOf(la, quadWhere)
  let cb = cstOf(lb, quadWhere)
  let order = cCmp(ca, cb)
  if order == 0: return newFloat(0.0)
  let (lo, hi, flip) = if order < 0: (ca, cb, false) else: (cb, ca, true)
  let loQ = if lo.isRat: lo.ratOf else: ri(0)
  let hiQ = if hi.isRat: hi.ratOf else: ri(0)
  var target = Dy(m: toBig(1), e: -90)
  template improper() =
    return improperValue(body, IEnd(c: ca, name: writtenOf(n.kids[0])), IEnd(c: cb, name: writtenOf(n.kids[1])))
  try:
    let r0 = quadLevel(body, evalCst(lo, 128), evalCst(hi, 128), 96, Dy(m: toBig(1), e: 4096),
                       lo.isRat, hi.isRat, loQ, hiQ)
    if not contains0(r0):
      target = Dy(m: toBig(1), e: mag(if r0.lo.sgn > 0: r0.lo else: -r0.hi) - 92)
  except QuadUnbounded:
    improper()
  for p in [96, 192, 384, 768, 1536, 3072]:
    let a = evalCst(lo, p + 32)
    let b = evalCst(hi, p + 32)
    var r: Iv
    try:
      r = quadLevel(body, a, b, p, target, lo.isRat, hi.isRat, loQ, hiQ)
    except IvError:
      continue
    except QuadUnbounded:
      improper()
    if flip: r = ivNeg(r)
    let x1 = toFloatScaled(r.lo.m, r.lo.e)
    let x2 = toFloatScaled(r.hi.m, r.hi.e)
    if cast[uint64](x1) == cast[uint64](x2): return newFloat(x1)
    let tiny = Dy(m: toBig(1), e: -1076)
    if cmpDy(r.lo, -tiny) > 0 and cmpDy(r.hi, tiny) < 0: return newFloat(0.0)
    target = if contains0(r): Dy(m: toBig(1), e: -(2 * p - 8))
             else: Dy(m: toBig(1), e: mag(if r.lo.sgn > 0: r.lo else: -r.hi) - (2 * p + 8))
  undecided(boundsTooWide(3072))
