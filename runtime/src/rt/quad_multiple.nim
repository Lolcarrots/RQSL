type
  MIdx = ref object
    d, n: int
    mons: seq[seq[int]]
    start: seq[int]
    unit: seq[int]
    trip: seq[seq[seq[(int, int, int)]]]
  MT = seq[Iv]
  MSt = object
    d, n, w: int
    ix: MIdx
    consts: Table[pointer, Iv]

var midxCache {.threadvar.}: Table[int, MIdx]

proc mIdx(d, n: int): MIdx =
  let key = d * 1000 + n
  if key in midxCache: return midxCache[key]
  let r = MIdx(d: d, n: n)
  var table = initTable[seq[int], int]()
  r.start = newSeq[int](n + 2)
  proc gen(prefix: seq[int]; left, v: int) =
    if v == d - 1:
      var m = prefix
      m.add left
      table[m] = r.mons.len
      r.mons.add m
      return
    var a = left
    while a >= 0:
      gen(prefix & @[a], left - a, v + 1)
      dec a
  for k in 0 .. n:
    r.start[k] = r.mons.len
    gen(@[], k, 0)
  r.start[n + 1] = r.mons.len
  r.unit = newSeq[int](d)
  for v in 0 ..< d:
    var m = newSeq[int](d)
    m[v] = 1
    r.unit[v] = if n >= 1: table[m] else: -1
  r.trip = newSeq[seq[seq[(int, int, int)]]](n + 1)
  for p in 0 .. n:
    r.trip[p] = newSeq[seq[(int, int, int)]](n + 1 - p)
    for q in 0 .. n - p:
      for i in r.start[p] ..< r.start[p + 1]:
        for j in r.start[q] ..< r.start[q + 1]:
          var m = newSeq[int](d)
          for v in 0 ..< d: m[v] = r.mons[i][v] + r.mons[j][v]
          r.trip[p][q].add (i, j, table[m])
  midxCache[key] = r
  r

proc mtC(st: MSt; c: Iv): MT =
  result = newSeq[Iv](st.ix.mons.len)
  result[0] = c
  for k in 1 ..< result.len: result[k] = ivI(0)

proc mtVar(st: MSt; v: int; c: Iv): MT =
  result = mtC(st, c)
  if st.n >= 1: result[st.ix.unit[v]] = ivI(1)

proc mtAdd(a, b: MT; w: int): MT =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivAdd(a[k], b[k], w)

proc mtSub(a, b: MT; w: int): MT =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivSub(a[k], b[k], w)

proc mtNeg(a: MT): MT =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivNeg(a[k])

proc mtScale(a: MT; c: Iv; w: int): MT =
  result = newSeq[Iv](a.len)
  for k in 0 ..< a.len: result[k] = ivMul(a[k], c, w)

proc partZero(st: MSt; a: MT; p: int): bool =
  for i in st.ix.start[p] ..< st.ix.start[p + 1]:
    if not ivZ(a[i]): return false
  true

proc mulPart(st: MSt; acc: var MT; a: MT; p: int; b: MT; q: int; factor: int64) =
  let w = st.w
  if st.partZero(a, p) or st.partZero(b, q): return
  if factor == 1:
    for (i, j, k) in st.ix.trip[p][q]:
      if ivZ(a[i]) or ivZ(b[j]): continue
      acc[k] = ivAdd(acc[k], ivMul(a[i], b[j], w), w)
    return
  let s = st.ix.start[p + q]
  let e = st.ix.start[p + q + 1]
  var tmp = newSeq[Iv](e - s)
  for i in 0 ..< tmp.len: tmp[i] = ivI(0)
  for (i, j, k) in st.ix.trip[p][q]:
    if ivZ(a[i]) or ivZ(b[j]): continue
    tmp[k - s] = ivAdd(tmp[k - s], ivMul(a[i], b[j], w), w)
  let f = ivI(factor)
  for i in 0 ..< tmp.len: acc[s + i] = ivAdd(acc[s + i], ivMul(tmp[i], f, w), w)

proc partOf(st: MSt; k: int): (int, int) = (st.ix.start[k], st.ix.start[k + 1])

proc mtMul(st: MSt; a, b: MT): MT =
  result = mtC(st, ivI(0))
  for p in 0 .. st.n:
    for q in 0 .. st.n - p:
      st.mulPart(result, a, p, b, q, 1)

proc mtDiv(st: MSt; a, b: MT): MT =
  if contains0(b[0]): qfail()
  let w = st.w
  result = mtC(st, ivI(0))
  var negr = mtC(st, ivI(0))
  var acc = mtC(st, ivI(0))
  for k in 0 .. st.n:
    let (s, e) = st.partOf(k)
    for i in s ..< e: acc[i] = a[i]
    for j in 0 ..< k: st.mulPart(acc, negr, j, b, k - j, 1)
    for i in s ..< e:
      result[i] = ivDiv(acc[i], b[0], w)
      negr[i] = ivNeg(result[i])

proc eulerSum(st: MSt; acc: var MT; a: MT; f: MT; k: int) =
  for j in 1 .. k: st.mulPart(acc, a, j, f, k - j, int64(j))

proc divPart(st: MSt; dst: var MT; src: MT; k: int; by: Iv) =
  let (s, e) = st.partOf(k)
  for i in s ..< e: dst[i] = ivDiv(src[i], by, st.w)

proc mtExp(st: MSt; a: MT): MT =
  result = mtC(st, ivExp(a[0], st.w))
  for k in 1 .. st.n:
    var acc = mtC(st, ivI(0))
    st.eulerSum(acc, a, result, k)
    st.divPart(result, acc, k, ivI(int64(k)))

proc mtLn(st: MSt; a: MT): MT =
  let w = st.w
  result = mtC(st, ivLn(a[0], w))
  var negf = mtC(st, ivI(0))
  for k in 1 .. st.n:
    var acc = mtC(st, ivI(0))
    let (s, e) = st.partOf(k)
    for i in s ..< e: acc[i] = ivMul(a[i], ivI(int64(k)), w)
    for j in 1 ..< k: st.mulPart(acc, negf, j, a, k - j, int64(j))
    st.divPart(result, acc, k, ivMul(a[0], ivI(int64(k)), w))
    for i in s ..< e: negf[i] = ivNeg(result[i])

proc mtSinCos(st: MSt; a: MT; hyper: bool): (MT, MT) =
  let w = st.w
  var s, c: MT
  if hyper:
    let e = ivExp(a[0], w)
    let ei = ivDiv(ivI(1), e, w)
    s = mtC(st, ivScale2(ivSub(e, ei, w), -1))
    c = mtC(st, ivScale2(ivAdd(e, ei, w), -1))
  else:
    s = mtC(st, ivSin(a[0], w))
    c = mtC(st, ivCos(a[0], w))
  for k in 1 .. st.n:
    var accS = mtC(st, ivI(0))
    var accC = mtC(st, ivI(0))
    st.eulerSum(accS, a, c, k)
    st.eulerSum(accC, a, s, k)
    st.divPart(s, accS, k, ivI(int64(k)))
    st.divPart(c, accC, k, ivI(if hyper: int64(k) else: -int64(k)))
  (s, c)

proc mtEulerOf(st: MSt; a, q: MT; f0: Iv): MT =
  result = mtC(st, f0)
  for k in 1 .. st.n:
    var acc = mtC(st, ivI(0))
    st.eulerSum(acc, a, q, k)
    st.divPart(result, acc, k, ivI(int64(k)))

proc mtPowInt(st: MSt; a: MT; q: int64): MT =
  if q == 0: return mtC(st, ivI(1))
  if q < 0: return st.mtDiv(mtC(st, ivI(1)), st.mtPowInt(a, -q))
  var r = mtC(st, ivI(1))
  var b = a
  var e = q
  while e > 0:
    if (e and 1) == 1: r = st.mtMul(r, b)
    e = e shr 1
    if e > 0: b = st.mtMul(b, b)
  r

var mFaceLo {.threadvar.}: seq[Rat]
var mFaceHi {.threadvar.}: seq[Rat]
var mHasLo {.threadvar.}: seq[bool]
var mHasHi {.threadvar.}: seq[bool]
var mInner {.threadvar.}: seq[Iv]
var mHasCut {.threadvar.}: bool
var mCutAxis {.threadvar.}: int
var mCutAt {.threadvar.}: Rat

proc affineM(x: Lx; d: int; slope: var seq[Rat]; icept: var Rat): bool =
  case x.kind
  of lxVar:
    if x.vi < 1 or x.vi > d: return false
    slope = newSeq[Rat](d)
    for v in 0 ..< d: slope[v] = ri(0)
    slope[x.vi - 1] = ri(1)
    icept = ri(0)
    true
  of lxConst:
    if not x.c.isRat: return false
    slope = newSeq[Rat](d)
    for v in 0 ..< d: slope[v] = ri(0)
    icept = x.c.ratOf
    true
  of lxAdd, lxSub, lxMul, lxDiv:
    var s0, s1: seq[Rat]
    var i0, i1: Rat
    if not affineM(x.k[0], d, s0, i0) or not affineM(x.k[1], d, s1, i1): return false
    proc flat(s: seq[Rat]): bool =
      for r in s:
        if not r.num.isZero: return false
      true
    slope = newSeq[Rat](d)
    case x.kind
    of lxAdd:
      for v in 0 ..< d: slope[v] = s0[v] + s1[v]
      icept = i0 + i1
    of lxSub:
      for v in 0 ..< d: slope[v] = s0[v] - s1[v]
      icept = i0 - i1
    of lxMul:
      if flat(s0):
        for v in 0 ..< d: slope[v] = i0 * s1[v]
      elif flat(s1):
        for v in 0 ..< d: slope[v] = s0[v] * i1
      else: return false
      icept = i0 * i1
    else:
      if not flat(s1) or i1.num.isZero: return false
      for v in 0 ..< d: slope[v] = s0[v] / i1
      icept = i0 / i1
    true
  of lxNeg:
    var s0: seq[Rat]
    var i0: Rat
    if not affineM(x.k[0], d, s0, i0): return false
    slope = newSeq[Rat](d)
    for v in 0 ..< d: slope[v] = ri(0) - s0[v]
    icept = ri(0) - i0
    true
  else: false

proc stepAxis(l, r: Lx; k: Rat; d: int; axis: var int; t: var Rat): bool =
  if l.isNil: return false
  var s0: seq[Rat]
  var i0: Rat
  if not affineM(l, d, s0, i0): return false
  if not r.isNil:
    var s1: seq[Rat]
    var i1: Rat
    if not affineM(r, d, s1, i1): return false
    for v in 0 ..< d: s0[v] = s0[v] - s1[v]
    i0 = i0 - i1
  axis = -1
  for v in 0 ..< d:
    if not s0[v].num.isZero:
      if axis >= 0: return false
      axis = v
  if axis < 0: return false
  t = (k - i0) / s0[axis]
  true

proc atFaceM(l, r: Lx; k: Rat; d: int): bool =
  var axis: int
  var t: Rat
  if not stepAxis(l, r, k, d, axis, t): return false
  (mHasLo[axis] and t == mFaceLo[axis]) or (mHasHi[axis] and t == mFaceHi[axis])

proc noteCutM(l, r: Lx; k: Rat; d: int) =
  if mHasCut: return
  var axis: int
  var t: Rat
  if not stepAxis(l, r, k, d, axis, t): return
  let ti = ratIv(t, 64)
  if cmpDy(mInner[axis].lo, ti.lo) < 0 and cmpDy(ti.hi, mInner[axis].hi) < 0:
    mCutAxis = axis
    mCutAt = t
    mHasCut = true

var mWhere {.threadvar.}: string
var mFailAxes {.threadvar.}: int

proc varsOf(x: Lx): int =
  if x.isNil: return 0
  if x.kind == lxVar: return (if x.vi >= 1: 1 shl (x.vi - 1) else: 0)
  for k in x.k: result = result or varsOf(k)
  if x.kind == lxCases:
    proc lcVars(c: Lc): int =
      case c.kind
      of lcRel: varsOf(c.l) or varsOf(c.r)
      of lcNot: lcVars(c.a)
      of lcAnd, lcOr, lcXor: lcVars(c.a) or lcVars(c.b)
      else: 0
    for c in x.conds: result = result or lcVars(c)

proc mfail(x: Lx) {.noreturn.} =
  if mFailAxes == 0: mFailAxes = varsOf(x)
  qfail()

proc mUndefined(what: string) {.noreturn.} =
  fail("The integral is not defined: " & what & " on part of its region (" & mWhere & ").")

proc constIvM(c: Lx; st: var MSt): Iv =
  let key = cast[pointer](c)
  if key in st.consts: return st.consts[key]
  result = evalCst(c.c, st.w)
  st.consts[key] = result

proc evMT(x: Lx; st: var MSt; pt, rg: seq[MT]): (MT, MT)

proc boundSignM(e: Lx; w, d: int; Ys: seq[Iv]; nonneg: bool; left: int): bool =
  var st1 = MSt(d: d, n: 1, w: w, ix: mIdx(d, 1))
  var pt, rg: seq[MT]
  for v in 0 ..< d:
    pt.add st1.mtVar(v, ivScale2(ivAdd(iv(Ys[v].lo), iv(Ys[v].hi), w), -1))
    rg.add st1.mtVar(v, Ys[v])
  let (_, r) = evMT(e, st1, pt, rg)
  let R = r[0]
  if nonneg and R.lo.sgn >= 0: return true
  if not nonneg and R.hi.sgn <= 0: return true
  if (nonneg and R.hi.sgn < 0) or (not nonneg and R.lo.sgn > 0) or left == 0: return false
  for v in 0 ..< d:
    if cmpDy(Ys[v].lo, Ys[v].hi) == 0: continue
    let g = r[st1.ix.unit[v]]
    var low: bool
    if g.lo.sgn >= 0: low = nonneg
    elif g.hi.sgn <= 0: low = not nonneg
    else: continue
    var Z = Ys
    Z[v] = if low: iv(Ys[v].lo) else: iv(Ys[v].hi)
    return boundSignM(e, w, d, Z, nonneg, left - 1)
  false

proc signByFacesM(l, r: Lx; st: MSt; rg: seq[MT]): int =
  let d = st.d
  var Ys: seq[Iv]
  for v in 0 ..< d: Ys.add rg[v][0]
  let e = lx2(lxSub, l, r)
  let saved = (mHasLo, mHasHi, mHasCut, mCutAxis, mCutAt, mFailAxes)
  for v in 0 ..< mHasLo.len: mHasLo[v] = false
  for v in 0 ..< mHasHi.len: mHasHi[v] = false
  mHasCut = true
  try:
    if boundSignM(e, st.w, d, Ys, true, d): result = 1
    elif boundSignM(e, st.w, d, Ys, false, d): result = -1
  except QuadFail, IvError:
    result = 0
  (mHasLo, mHasHi, mHasCut, mCutAxis, mCutAt, mFailAxes) = saved

proc condOnM(c: Lc; st: var MSt; pt, rg: seq[MT]): bool =
  case c.kind
  of lcConst: c.truth
  of lcNot: not condOnM(c.a, st, pt, rg)
  of lcAnd: condOnM(c.a, st, pt, rg) and condOnM(c.b, st, pt, rg)
  of lcOr: condOnM(c.a, st, pt, rg) or condOnM(c.b, st, pt, rg)
  of lcXor: condOnM(c.a, st, pt, rg) xor condOnM(c.b, st, pt, rg)
  of lcRel:
    let (lp, lr) = evMT(c.l, st, pt, rg)
    let (rp, rr) = evMT(c.r, st, pt, rg)
    let dr = ivSub(lr[0], rr[0], st.w)
    let dp = mtSub(lp, rp, st.w)
    var s = qSign(dr)
    let isZero = dr.lo.isZero and dr.hi.isZero
    let fewZeros = s != 0 or (not isZero and nonzeroSeries(dp))
    if c.rop in {roEq, roNe} and (isZero or fewZeros):
      return (c.rop == roEq) == isZero
    if s == 0 and fewZeros:
      if dr.lo.sgn >= 0: s = 1
      elif dr.hi.sgn <= 0: s = -1
    if s == 0 and not isZero and atFaceM(c.l, c.r, ri(0), st.d):
      s = qSign(dp[0])
    if s == 0 and not isZero:
      noteCutM(c.l, c.r, ri(0), st.d)
      mfail(lx2(lxSub, c.l, c.r))
    case c.rop
    of roLt, roGe:
      let lt = s < 0
      (if c.rop == roLt: lt else: not lt)
    of roGt, roLe:
      let gt = s > 0
      (if c.rop == roGt: gt else: not gt)
    else: mfail(lx2(lxSub, c.l, c.r))

proc floorMT(a, b: MT; kind: int; st: MSt; arg: Lx): (MT, MT) =
  let r = b[0]
  let lo = stepOf(r.lo, kind)
  let hi = stepOf(r.hi, kind)
  var val: BigInt
  if lo == hi: val = lo
  elif st.n == 0:
    return (mtC(st, Iv(lo: dyB(stepOf(a[0].lo, kind)), hi: dyB(stepOf(a[0].hi, kind)))),
            mtC(st, Iv(lo: dyB(lo), hi: dyB(hi))))
  else:
    proc stepAt(v: BigInt): Rat =
      case kind
      of 0: rat(v + toBig(1), toBig(1))
      of 1: rat(v, toBig(1))
      else: rat(v * toBig(2) + toBig(1), toBig(2))
    if hi == lo + toBig(1) and atFaceM(arg, nil, stepAt(lo), st.d):
      let m0 = stepOf(a[0].lo, kind)
      if m0 == stepOf(a[0].hi, kind):
        let c = iv(dyB(m0))
        return (mtC(st, c), mtC(st, c))
    noteCutM(arg, nil, stepAt(lo), st.d)
    noteCutM(arg, nil, stepAt(lo + toBig(1)), st.d)
    mfail(arg)
  let c = iv(dyB(val))
  (mtC(st, c), mtC(st, c))

proc evMT(x: Lx; st: var MSt; pt, rg: seq[MT]): (MT, MT) =
  let w = st.w
  template sub(i: int): (MT, MT) = evMT(x.k[i], st, pt, rg)
  case x.kind
  of lxVar:
    if x.vi < 1 or x.vi > st.d: cannotWorkOut("an integral inside a limit or a derivative")
    (pt[x.vi - 1], rg[x.vi - 1])
  of lxConst:
    let c = constIvM(x, st)
    (mtC(st, c), mtC(st, c))
  of lxAdd:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (mtAdd(a, c, w), mtAdd(b, d, w))
  of lxSub:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (mtSub(a, c, w), mtSub(b, d, w))
  of lxMul:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    (st.mtMul(a, c), st.mtMul(b, d))
  of lxDiv:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    if d[0].lo.isZero and d[0].hi.isZero: mUndefined("it divides by 0")
    if contains0(d[0]): mfail(x.k[1])
    (st.mtDiv(a, c), st.mtDiv(b, d))
  of lxNeg:
    let (a, b) = sub(0)
    (mtNeg(a), mtNeg(b))
  of lxPow:
    let (a, b) = sub(0)
    let e = x.k[1]
    if e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt and bitLen(e.c.ratOf.num) < 30:
      let q = e.c.ratOf.num.toInt64
      if q < 0 and b[0].lo.isZero and b[0].hi.isZero: mUndefined(zeroPower)
      return (st.mtPowInt(a, q), st.mtPowInt(b, q))
    let (c, d) = sub(1)
    let s = qSign(b[0])
    if s < 0: mUndefined(brokenPower)
    if s == 0: mfail(x.k[0])
    (st.mtExp(st.mtMul(c, st.mtLn(a))), st.mtExp(st.mtMul(d, st.mtLn(b))))
  of lxRoot:
    let (a, b) = sub(0)
    let s = qSign(b[0])
    let rn = x.rootN
    if s == 0: mfail(x.k[0])
    if s < 0 and rn mod 2 == 0: mUndefined(evenRoot)
    let inv = ivDiv(ivI(1), ivI(int64(rn)), w)
    if s > 0:
      return (st.mtExp(mtScale(st.mtLn(a), inv, w)), st.mtExp(mtScale(st.mtLn(b), inv, w)))
    (mtNeg(st.mtExp(mtScale(st.mtLn(mtNeg(a)), inv, w))),
     mtNeg(st.mtExp(mtScale(st.mtLn(mtNeg(b)), inv, w))))
  of lxAbs:
    let (a, b) = sub(0)
    if b[0].lo.sgn >= 0: (a, b)
    elif b[0].hi.sgn <= 0: (mtNeg(a), mtNeg(b))
    elif atFaceM(x.k[0], nil, ri(0), st.d) and qSign(a[0]) != 0:
      if qSign(a[0]) > 0: (a, b) else: (mtNeg(a), mtNeg(b))
    elif st.n == 0:
      proc absIv(v: Iv): Iv =
        if v.lo.sgn >= 0: v
        elif v.hi.sgn <= 0: ivNeg(v)
        else: Iv(lo: dy(0), hi: ivAbsMax(v))
      (mtC(st, absIv(a[0])), mtC(st, absIv(b[0])))
    else:
      noteCutM(x.k[0], nil, ri(0), st.d)
      mfail(x.k[0])
  of lxFloor, lxCeil, lxRound:
    let (a, b) = sub(0)
    floorMT(a, b, (if x.kind == lxFloor: 0 elif x.kind == lxCeil: 1 else: 2), st, x.k[0])
  of lxMin, lxMax:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    var dd = ivSub(b[0], d[0], w)
    if dd.lo.sgn < 0 and dd.hi.sgn > 0 and st.n == 0:
      proc mm(p, q: Iv): Iv =
        if x.kind == lxMin: Iv(lo: (if p.lo < q.lo: p.lo else: q.lo), hi: (if p.hi < q.hi: p.hi else: q.hi))
        else: Iv(lo: (if q.lo < p.lo: p.lo else: q.lo), hi: (if q.hi < p.hi: p.hi else: q.hi))
      return (mtC(st, mm(a[0], c[0])), mtC(st, mm(b[0], d[0])))
    if dd.lo.sgn < 0 and dd.hi.sgn > 0:
      let dm = ivSub(a[0], c[0], w)
      if atFaceM(x.k[0], x.k[1], ri(0), st.d) and qSign(dm) != 0:
        dd = dm
      else:
        let sg = signByFacesM(x.k[0], x.k[1], st, rg)
        if sg != 0: dd = ivI(int64(sg))
        else:
          noteCutM(x.k[0], x.k[1], ri(0), st.d)
          mfail(x)
    let firstSmaller = dd.hi.sgn <= 0
    if (x.kind == lxMin) == firstSmaller: (a, b) else: (c, d)
  of lxMod:
    let (a, b) = sub(0)
    let (c, d) = sub(1)
    if d[0].lo.isZero and d[0].hi.isZero: mUndefined("a modulo by 0")
    if contains0(d[0]): mfail(x.k[1])
    let (qa, qb) = floorMT(st.mtDiv(a, c), st.mtDiv(b, d), 0, st, lx2(lxDiv, x.k[0], x.k[1]))
    (mtSub(a, st.mtMul(c, qa), w), mtSub(b, st.mtMul(d, qb), w))
  of lxFact, lxBinom:
    cannotWorkOut(changingFactorial)
  of lxCases:
    for i, c in x.conds:
      if condOnM(c, st, pt, rg): return evMT(x.k[i], st, pt, rg)
    evMT(x.k[^1], st, pt, rg)
  of lxNone: mUndefined("it has no value (\\varnothing)")
  of lxFn:
    let (a, b) = sub(0)
    let one = mtC(st, ivI(1))
    case x.fn
    of "sin", "cos", "tan", "cot", "sec", "csc":
      let (sa, ca) = st.mtSinCos(a, false)
      let (sb, cb) = st.mtSinCos(b, false)
      case x.fn
      of "sin": (sa, sb)
      of "cos": (ca, cb)
      of "tan":
        if cb[0].lo.isZero and cb[0].hi.isZero: mUndefined("\\tan is not defined")
        if contains0(cb[0]): mfail(x.k[0])
        (st.mtDiv(sa, ca), st.mtDiv(sb, cb))
      of "cot":
        if sb[0].lo.isZero and sb[0].hi.isZero: mUndefined("\\cot is not defined")
        if contains0(sb[0]): mfail(x.k[0])
        (st.mtDiv(ca, sa), st.mtDiv(cb, sb))
      of "sec":
        if contains0(cb[0]): mfail(x.k[0])
        (st.mtDiv(one, ca), st.mtDiv(one, cb))
      else:
        if contains0(sb[0]): mfail(x.k[0])
        (st.mtDiv(one, sa), st.mtDiv(one, sb))
    of "asin", "acos":
      let r = b[0]
      if cmpDy(r.lo, dy(1)) > 0 or cmpDy(r.hi, dy(-1)) < 0:
        mUndefined(farArc)
      if not (cmpDy(r.lo, dy(-1)) > 0 and cmpDy(r.hi, dy(1)) < 0): mfail(x.k[0])
      let half = ivDiv(ivI(-1), ivI(2), w)
      template asinMT(t: MT): MT =
        st.mtEulerOf(t, st.mtExp(mtScale(st.mtLn(mtSub(one, st.mtMul(t, t), w)), half, w)),
                     ivAsin(t[0], w))
      let (p1, p2) = (asinMT(a), asinMT(b))
      if x.fn == "asin": (p1, p2)
      else:
        let hp = mtC(st, ivScale2(piIv(w), -1))
        (mtSub(hp, p1, w), mtSub(hp, p2, w))
    of "atan":
      template atanMT(t: MT): MT =
        st.mtEulerOf(t, st.mtDiv(one, mtAdd(one, st.mtMul(t, t), w)), ivAtan(t[0], w))
      (atanMT(a), atanMT(b))
    of "exp": (st.mtExp(a), st.mtExp(b))
    of "ln":
      let s = qSign(b[0])
      if s < 0 or (b[0].lo.isZero and b[0].hi.isZero):
        mUndefined(lowLog)
      if s == 0: mfail(x.k[0])
      (st.mtLn(a), st.mtLn(b))
    of "sinh", "cosh", "tanh":
      let (sa, ca) = st.mtSinCos(a, true)
      let (sb, cb) = st.mtSinCos(b, true)
      case x.fn
      of "sinh": (sa, sb)
      of "cosh": (ca, cb)
      else: (st.mtDiv(sa, ca), st.mtDiv(sb, cb))
    else: cannotWorkOut("the function " & x.fn & " in an integral")

proc rangeM(x: Lx; st: var MSt; Xs: seq[Iv]): Iv =
  let w = st.w
  let d = st.d
  template sub(i: int): Iv = rangeM(x.k[i], st, Xs)
  proc order0(): Iv =
    var st0 = MSt(d: d, n: 0, w: w, ix: mIdx(d, 0))
    var vs: seq[MT]
    for v in 0 ..< d: vs.add @[Xs[v]]
    let (_, r) = evMT(x, st0, vs, vs)
    r[0]
  case x.kind
  of lxVar:
    if x.vi < 1 or x.vi > st.d: cannotWorkOut("an integral inside a limit or a derivative")
    Xs[x.vi - 1]
  of lxConst: constIvM(x, st)
  of lxAdd: ivAdd(sub(0), sub(1), w)
  of lxSub: ivSub(sub(0), sub(1), w)
  of lxMul: ivMul(sub(0), sub(1), w)
  of lxDiv:
    let d = sub(1)
    if d.lo.isZero and d.hi.isZero: mUndefined("it divides by 0")
    if contains0(d): mfail(x.k[1])
    ivDiv(sub(0), d, w)
  of lxNeg: ivNeg(sub(0))
  of lxAbs:
    let a = sub(0)
    if a.lo.sgn >= 0: a
    elif a.hi.sgn <= 0: ivNeg(a)
    else: Iv(lo: dy(0), hi: ivAbsMax(a))
  of lxFloor, lxCeil, lxRound:
    let a = sub(0)
    Iv(lo: addExact(a.lo, dy(-1)), hi: addExact(a.hi, dy(1)))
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
      let v = rangeM(x.k[i], st, Xs)
      r = if any: ivHull(r, v) else: v
      any = true
    if not any: mUndefined("it has no value (\\varnothing)")
    if none: Iv(lo: addExact(r.lo, dy(-1)), hi: addExact(r.hi, dy(1))) else: r
  of lxRoot, lxPow:
    let e = if x.kind == lxPow: x.k[1] else: nil
    let wholeExp = e != nil and e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt
    if wholeExp or (x.kind == lxPow and e.kind != lxConst): return order0()
    var a = sub(0)
    let noise = Dy(m: toBig(-1), e: -(w - 16))
    if a.lo.sgn < 0:
      if x.kind == lxRoot and x.rootN mod 2 == 1: return order0()
      if a.hi.sgn < 0:
        mUndefined(if x.kind == lxRoot: evenRoot
                   else: brokenPower)
      if cmpDy(a.lo, noise) < 0: mfail(x.k[0])
      a = Iv(lo: dy(0), hi: a.hi)
    let q = if x.kind == lxRoot: ivDiv(ivI(1), ivI(int64(x.rootN)), w) else: constIvM(e, st)
    if q.lo.sgn <= 0: qfail()
    proc powAt(d: Dy; up: bool): Dy =
      if d.isZero: return d
      let r = ivExp(ivMul(q, ivLn(iv(d), w), w), w)
      if up: r.hi else: r.lo
    Iv(lo: powAt(a.lo, false), hi: powAt(a.hi, true))
  else: order0()

type MBox = object
  lo, hi: seq[Iv]
  hasLoQ, hasHiQ: seq[bool]
  loQ, hiQ: seq[Rat]
  depth: int
  enc: Iv
  unbounded: bool
  width: Dy
  hasCut: bool
  cutAxis: int
  cut: Rat
  failAxes: int
  share: seq[float64]
  rough: bool

proc `<`(a, b: MBox): bool =
  if a.unbounded != b.unbounded: return a.unbounded
  if a.unbounded and a.depth != b.depth: return a.depth < b.depth
  let c = cmpDy(a.width, b.width)
  if c != 0: return c > 0
  for v in 0 ..< a.lo.len:
    let k = cmpDy(a.lo[v].lo, b.lo[v].lo)
    if k != 0: return k < 0
  false

proc encloseBox(body: Lx; bx: var MBox; st: var MSt; rough = false) =
  let w = st.w
  let d = st.d
  var cs, hs, Xs: seq[Iv]
  mInner = newSeq[Iv](d)
  for v in 0 ..< d:
    cs.add ivScale2(ivAdd(bx.lo[v], bx.hi[v], w), -1)
    hs.add ivScale2(ivSub(bx.hi[v], bx.lo[v], w), -1)
    Xs.add Iv(lo: bx.lo[v].lo, hi: bx.hi[v].hi)
    mInner[v] = Iv(lo: bx.lo[v].hi, hi: bx.hi[v].lo)
  mFaceLo = bx.loQ
  mFaceHi = bx.hiQ
  mHasLo = bx.hasLoQ
  mHasHi = bx.hasHiQ
  mHasCut = false
  mFailAxes = 0
  bx.share = newSeq[float64](d)
  var rangeEnc: Iv
  try:
    rangeEnc = rangeM(body, st, Xs)
  except QuadFail, IvError:
    bx.unbounded = true
    bx.failAxes = mFailAxes
    return
  mFailAxes = 0
  bx.rough = rough
  if rough:
    var vol = ivI(1)
    for v in 0 ..< d: vol = ivMul(vol, ivScale2(hs[v], 1), w)
    bx.enc = ivMul(vol, rangeEnc, w)
    bx.width = norm(addExact(bx.enc.hi, -bx.enc.lo))
    return
  var ok = true
  try:
    var pt, rg: seq[MT]
    for v in 0 ..< d:
      pt.add st.mtVar(v, cs[v])
      rg.add st.mtVar(v, Xs[v])
    let (p, r) = evMT(body, st, pt, rg)
    var wt = newSeq[seq[Iv]](d)
    for v in 0 ..< d:
      wt[v] = newSeq[Iv](st.n + 1)
      var hp = hs[v]
      for a in 0 .. st.n:
        wt[v][a] = ivDivInt(ivScale2(hp, 1), int64(a + 1), w)
        hp = ivMul(hp, hs[v], w)
    var s = ivI(0)
    let ix = st.ix
    for k in 0 ..< ix.start[st.n]:
      var allEven = true
      for v in 0 ..< d:
        if ix.mons[k][v] mod 2 == 1: allEven = false
      if not allEven: continue
      var t = p[k]
      for v in 0 ..< d: t = ivMul(t, wt[v][ix.mons[k][v]], w)
      s = ivAdd(s, t, w)
    for k in ix.start[st.n] ..< ix.start[st.n + 1]:
      var allEven = true
      for v in 0 ..< d:
        if ix.mons[k][v] mod 2 == 1: allEven = false
      var c = r[k]
      if not allEven:
        let m = ivAbsMax(c)
        c = Iv(lo: -m, hi: m)
      for v in 0 ..< d: c = ivMul(c, wt[v][ix.mons[k][v]], w)
      s = ivAdd(s, c, w)
      let m = ivAbsMax(c)
      let size = toFloatScaled(m.m, m.e)
      for v in 0 ..< d: bx.share[v] += size * float64(ix.mons[k][v])
    bx.enc = s
  except QuadFail, IvError:
    ok = false
  if not ok:
    bx.hasCut = mHasCut
    bx.cutAxis = mCutAxis
    bx.cut = mCutAt
    bx.failAxes = mFailAxes
    var vol = ivI(1)
    for v in 0 ..< d: vol = ivMul(vol, ivScale2(hs[v], 1), w)
    bx.enc = ivMul(vol, rangeEnc, w)
  bx.width = norm(addExact(bx.enc.hi, -bx.enc.lo))

type MEnd = object
  hasLoQ, hasHiQ: bool
  loQ, hiQ: Rat
  loC, hiC: Cst

proc unitEnd(): MEnd = MEnd(hasLoQ: true, hasHiQ: true, loQ: ri(0), hiQ: ri(1))

proc noBound() {.noreturn.} =
  cannotWorkOut("an improper integral: no bound of the body is found on part of its region (" & mWhere & ")")

proc quadLevelM(body: Lx; d, p: int; target0: Dy; ends: seq[MEnd]): Iv =
  let orders = if d == 2: [20, 24, 30, 36, 44, 52] else: [12, 14, 16, 20, 24, 28]
  let lvl = (if p <= 96: 0 elif p <= 192: 1 elif p <= 384: 2 elif p <= 768: 3 elif p <= 1536: 4 else: 5)
  let n = orders[lvl]
  var st = MSt(d: d, n: n, w: p + 32, ix: mIdx(d, n))
  let w = st.w
  var target = target0
  let maxDepth = d * (p div 2 + 24)
  var heap = initHeapQueue[MBox]()
  var done: seq[MBox]
  var finite = dy(0)
  var unbounded = 0
  proc note(q: MBox; sign: int) =
    if q.unbounded: unbounded += sign
    elif sign > 0: finite = norm(addExact(finite, q.width))
    else: finite = norm(addExact(finite, -q.width))
  var first = MBox(depth: 0)
  for v in 0 ..< d:
    let e = ends[v]
    first.lo.add (if e.hasLoQ: ratIv(e.loQ, w) else: evalCst(e.loC, w))
    first.hi.add (if e.hasHiQ: ratIv(e.hiQ, w) else: evalCst(e.hiC, w))
    first.hasLoQ.add e.hasLoQ
    first.hasHiQ.add e.hasHiQ
    first.loQ.add (if e.hasLoQ: e.loQ else: ri(0))
    first.hiQ.add (if e.hasHiQ: e.hiQ else: ri(0))
  encloseBox(body, first, st)
  note(first, 1)
  heap.push first
  var boxes = 1
  while heap.len > 0 and (unbounded > 0 or cmpDy(finite, target) > 0):
    let q = heap.pop()
    if q.unbounded and (q.depth >= d * 32 or unbounded > 256): noBound()
    if q.rough:
      note(q, -1)
      var r = q
      encloseBox(body, r, st)
      note(r, 1)
      heap.push r
      continue
    if q.depth >= maxDepth:
      done.add q
      note(q, -1)
      target = norm(addExact(target, -q.width))
      if target.sgn <= 0: break
      continue
    note(q, -1)
    var axis = 0
    var c: Iv
    var cq: Rat
    var hasCq = false
    if q.hasCut:
      axis = q.cutAxis
      c = ratIv(q.cut, w)
      cq = q.cut
      hasCq = true
    else:
      var bestShare = -1.0
      if q.failAxes == 0 and q.share.len == d:
        for v in 0 ..< d:
          if q.share[v] > bestShare:
            bestShare = q.share[v]
            axis = v
      if bestShare <= 0.0:
        let allowed = if q.failAxes != 0: q.failAxes else: (1 shl d) - 1
        var best: Iv
        var have = false
        for v in 0 ..< d:
          if (allowed and (1 shl v)) == 0: continue
          let s = ivSub(q.hi[v], q.lo[v], w)
          if not have or cmpDy(s.hi, best.hi) > 0:
            best = s
            axis = v
            have = true
      c = ivScale2(ivAdd(q.lo[axis], q.hi[axis], w), -1)
      if q.hasLoQ[axis] and q.hasHiQ[axis]:
        cq = (q.loQ[axis] + q.hiQ[axis]) * rat(toBig(1), toBig(2))
        hasCq = true
    var l = MBox(lo: q.lo, hi: q.hi, hasLoQ: q.hasLoQ, hasHiQ: q.hasHiQ, loQ: q.loQ, hiQ: q.hiQ,
                 depth: q.depth + 1)
    var r = l
    l.hi[axis] = c
    l.hasHiQ[axis] = hasCq
    l.hiQ[axis] = cq
    r.lo[axis] = c
    r.hasLoQ[axis] = hasCq
    r.loQ[axis] = cq
    encloseBox(body, l, st, rough = true)
    encloseBox(body, r, st, rough = true)
    note(l, 1)
    note(r, 1)
    heap.push l
    heap.push r
    boxes += 2
    if boxes > 6000:
      if unbounded > 0:
        noBound()
      undecided("working it out takes more boxes than are allowed")
  var all = done
  while heap.len > 0: all.add heap.pop()
  all.sort(proc (x, y: MBox): int =
    for v in 0 ..< d:
      let k = cmpDy(x.lo[v].lo, y.lo[v].lo)
      if k != 0: return k
    0)
  result = ivI(0)
  for q in all:
    if q.unbounded:
      noBound()
    result = ivAdd(result, q.enc, w)

type MLevel = object
  name: string
  lo, hi: seq[Node]
  region: bool

proc multiCore(rt: Runtime; sc: Scope; levels: seq[MLevel]; bodyNode: Node): Value

proc multiValue(rt: Runtime; n: Node; sc: Scope): Value =
  mWhere = writtenOf(n)
  var chain: seq[Node]
  var cur = n
  while cur.kind == nIntegral and cur.intForm == ifDefinite:
    chain.add cur
    if chain.len > 3:
      cannotWorkOut("an integral more than three deep (" & mWhere & ")")
    let b = cur.kids[2]
    if b != nil and b.kind == nIntegral and b.intForm == ifDefinite: cur = b
    else: break
  var levels: seq[MLevel]
  for c in chain:
    levels.add MLevel(name: c.intVar, lo: @[c.kids[0]], hi: @[c.kids[1]])
  rt.multiCore(sc, levels, chain[^1].kids[2])

proc regionValue(rt: Runtime; n: Node; sc: Scope): Value =
  mWhere = writtenOf(n)
  let tv = n.intVars
  let rname = nodeName(n.kids[0])
  var lows = newSeq[seq[Node]](tv.len)
  var highs = newSeq[seq[Node]](tv.len)
  var between: seq[(int, int, Node, Node)]
  proc bound(l: Node; op: RelOp; r: Node) =
    let li = tv.find(nodeName(unparen(l)))
    let ri = tv.find(nodeName(unparen(r)))
    let below = op in {roLt, roLe}
    if li >= 0 and ri >= 0: between.add (if below: (li, ri, l, r) else: (ri, li, r, l))
    elif li >= 0:
      if below: highs[li].add r else: lows[li].add r
    elif below: lows[ri].add l
    else: highs[ri].add l
  for t in rt.tctx(sc).te.lookupTraits(rname).get:
    if t.kind != trRow: continue
    var row = conv(t.j)
    while row.kids[1].kind == nRel:
      bound(row.kids[0], row.rop, row.kids[1].kids[0])
      row = row.kids[1]
    bound(row.kids[0], row.rop, row.kids[1])
  var uses = newSeq[set[int8]](tv.len)
  for k in 0 ..< tv.len:
    for b in lows[k] & highs[k]:
      for j, p in tv:
        if usesNames(b, toHashSet([p])): uses[k].incl int8(j)
  var perms: seq[seq[int]]
  proc permute(done: seq[int]) =
    if done.len == tv.len:
      perms.add done
      return
    for k in 0 ..< tv.len:
      if k notin done: permute(done & k)
  permute(@[])
  proc implied(k: int; below: bool; pos: seq[int]): seq[Node] =
    var found: seq[Node]
    var seen = @[k]
    proc follow(at: int) =
      for (a, b, na, nb) in between:
        if (if below: b else: a) != at: continue
        let (next, node) = if below: (a, na) else: (b, nb)
        if next in seen: continue
        seen.add next
        if pos[next] < pos[k]:
          found.add node
          continue
        for x in (if below: lows[next] else: highs[next]):
          var outside = true
          for j, v in tv:
            if pos[j] >= pos[k] and usesNames(x, toHashSet([v])): outside = false
          if outside: found.add x
        follow(next)
    follow(k)
    found
  var anyOrdered = false
  var missing = ""
  var chosen: seq[int]
  var chLo, chHi: seq[seq[Node]]
  for pm in perms:
    var pos = newSeq[int](tv.len)
    for i, k in pm: pos[k] = i
    var ok = true
    for k in 0 ..< tv.len:
      for j in uses[k]:
        if pos[int(j)] > pos[k]: ok = false
    if not ok: continue
    anyOrdered = true
    var lo = lows
    var hi = highs
    for (a, b, na, nb) in between:
      if pos[a] > pos[b]: hi[a].add nb
      else: lo[b].add na
    var gap = ""
    for k in pm:
      if lo[k].len == 0: lo[k] = implied(k, true, pos)
      if hi[k].len == 0: hi[k] = implied(k, false, pos)
      if lo[k].len == 0 or hi[k].len == 0:
        gap = tv[k] & " no " & (if lo[k].len == 0: "lower" else: "upper") & " bound"
        break
    if gap.len > 0:
      if missing.len == 0: missing = gap
      continue
    chosen = pm
    chLo = lo
    chHi = hi
    break
  if chosen.len == 0:
    if not anyOrdered:
      cannotWorkOut("a region whose bounds use one another in a circle (" & rname & " in " & mWhere &
             "): no order puts each variable inside those its bounds use")
    cannotWorkOut("a region that gives " & missing & " of its own (" & rname & " in " & mWhere & ")")
  var levels: seq[MLevel]
  for k in chosen:
    levels.add MLevel(name: tv[k], lo: chLo[k], hi: chHi[k], region: true)
  rt.multiCore(sc, levels, n.kids[1])

proc multiCore(rt: Runtime; sc: Scope; levels: seq[MLevel]; bodyNode: Node): Value =
  let d = levels.len
  if d > 3: cannotWorkOut("an integral more than three deep (" & mWhere & ")")
  for i in 0 ..< d:
    for j in i + 1 ..< d:
      if levels[i].name == levels[j].name:
        fail("Integrals inside one another need variables of their own: " & levels[i].name &
             " is the variable of two (" & mWhere & ").")
  beginExact()
  defer: endExact()
  proc isInf(n: Node): bool =
    n.kind == nSym and n.sym == "\\infty" or
      n.kind == nNeg and n.kids.len == 1 and isInf(n.kids[0])
  var env = LimEnv(v: "")
  var jac: Lx = nil
  var body: Lx
  var ends: seq[MEnd]
  try:
    for i, lv in levels:
      var a, b: Lx
      for k, x in lv.lo:
        if isInf(x): cannotWorkOut("an improper integral: a bound is \\infty (" & mWhere & ")")
        let t = toLx(rt, x, sc, env)
        a = if k == 0: t else: lx2(lxMax, a, t)
      for k, x in lv.hi:
        if isInf(x): cannotWorkOut("an improper integral: a bound is \\infty (" & mWhere & ")")
        let t = toLx(rt, x, sc, env)
        b = if k == 0: t else: lx2(lxMin, b, t)
      let u = Lx(kind: lxVar, vi: i + 1)
      if varsOf(a) == 0 and varsOf(b) == 0:
        let ca = cstOf(a, mWhere)
        let cb = cstOf(b, mWhere)
        let sg = cCmp(cb, ca)
        if sg == 0 or (sg < 0 and lv.region):
          return newFloat(0.0)
        let (lo, hi) = if sg > 0: (ca, cb) else: (cb, ca)
        var e = MEnd(loC: lo, hiC: hi)
        if lo.isRat:
          e.hasLoQ = true
          e.loQ = lo.ratOf
        if hi.isRat:
          e.hasHiQ = true
          e.hiQ = hi.ratOf
        ends.add e
        env.names[lv.name] = u
        if sg < 0:
          let m1 = lxC(cInt(-1))
          jac = if jac.isNil: m1 else: lx2(lxMul, jac, m1)
        continue
      ends.add unitEnd()
      let width = if lv.region: lx2(lxMax, lxC(cInt(0)), lx2(lxSub, b, a)) else: lx2(lxSub, b, a)
      env.names[lv.name] = lx2(lxAdd, a, lx2(lxMul, width, u))
      jac = if jac.isNil: width else: lx2(lxMul, jac, width)
    body = toLx(rt, bodyNode, sc, env)
    if not jac.isNil: body = lx2(lxMul, body, jac)
  except Unsupported as e:
    if e.msg.startsWith("\\infty inside"):
      cannotWorkOut("\\infty inside an integral's body (" & mWhere & ")")
    reraise(e, e.msg.replace("in a limit's body", "in an integral").replace(
      "in a limit", "in an integral").replace("a limit of ", "an integral of "))
  var target = Dy(m: toBig(1), e: -64)
  var relative = false
  block:
    let r0 = quadLevelM(body, d, 96, Dy(m: toBig(1), e: 4096), ends)
    if not contains0(r0):
      target = Dy(m: toBig(1), e: mag(if r0.lo.sgn > 0: r0.lo else: -r0.hi) - 64)
      relative = true
  var zeroTries = 0
  var zeroMag = 0
  template mayBeZero() =
    undecided("it is within 2^{" & $zeroMag & "} of 0 and may be exactly 0, and whether a multiple " &
              "integral is exactly 0 is not worked out")
  const levels = [96, 128, 160, 192, 256, 384, 512]
  for li, p in levels:
    var r: Iv
    try:
      r = quadLevelM(body, d, p, target, ends)
    except IvError:
      continue
    except LimitUndecided:
      if zeroTries > 0: mayBeZero()
      raise
    let x1 = toFloatScaled(r.lo.m, r.lo.e)
    let x2 = toFloatScaled(r.hi.m, r.hi.e)
    if cast[uint64](x1) == cast[uint64](x2): return newFloat(x1)
    let tiny = Dy(m: toBig(1), e: -1076)
    if cmpDy(r.lo, -tiny) > 0 and cmpDy(r.hi, tiny) < 0: return newFloat(0.0)
    if contains0(r):
      zeroMag = max(mag(r.hi), mag(-r.lo))
      inc zeroTries
      if zeroTries > 2: mayBeZero()
      target = Dy(m: toBig(1), e: zeroMag - 64)
      continue
    let size = mag(if r.lo.sgn > 0: r.lo else: -r.hi)
    let bits = if li + 1 < levels.len: levels[li + 1] - 32 else: p
    target = Dy(m: toBig(1), e: size - (if relative: bits else: 64))
    relative = true
  undecided(boundsTooWide(512))
