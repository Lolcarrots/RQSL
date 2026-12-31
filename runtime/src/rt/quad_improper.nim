type
  TM = object
    c: seq[Iv]
    r: Iv
  ABlock = object
    g: Rat
    j: int
    t: TM
  ATM = seq[ABlock]
  EndKind = enum ekLeft, ekRight, ekPosInf, ekNegInf
  ACtx = object
    n, w: int
    hk: int
    kind: EndKind
    at: Cst
    atIv: Iv
    atName: string
    st: QSt
  AtmShrink = object of CatchableError

const infK = high(int) div 4

var atmOsc {.threadvar.}: bool

proc ivZ(x: Iv): bool = x.lo.isZero and x.hi.isZero

proc shrink() {.noreturn.} = raise newException(AtmShrink, "")

proc hPow(ac: ACtx; e: int): Dy = Dy(m: toBig(1), e: -ac.hk * e)

proc sPow(ac: ACtx; e: int): Iv =
  if e == 0: ivI(1) else: Iv(lo: dy(0), hi: ac.hPow(e))

proc zerosIv(m: int): seq[Iv] =
  result = newSeq[Iv](m)
  for i in 0 ..< m: result[i] = ivI(0)

proc endText(ac: ACtx): string =
  case ac.kind
  of ekLeft, ekRight: quadVar & " = " & ac.atName
  of ekPosInf: quadVar & " = \\infty"
  of ekNegInf: quadVar & " = -\\infty"

proc atmNo(ac: ACtx; what: string) {.noreturn.} =
  cannotWorkOut("an improper integral: near " & ac.endText & " " & what & " (" & quadWhere & ")")

proc atmUndefined(ac: ACtx; what: string) {.noreturn.} =
  fail("The integral is not defined: " & what & " near " & ac.endText & " (" & quadWhere & ").")

proc tmConst(ac: ACtx; c: Iv): TM =
  result = TM(c: zerosIv(ac.n), r: ivI(0))
  result.c[0] = c

proc pval(t: TM): int =
  for i, c in t.c:
    if not ivZ(c): return i
  infK

proc polyRange(ac: ACtx; c: seq[Iv]; k: int): Iv =
  if k >= c.len: return ivI(0)
  let S = Iv(lo: dy(0), hi: ac.hPow(1))
  result = c[^1]
  var i = c.len - 2
  while i >= k:
    result = ivAdd(ivMul(result, S, ac.w), c[i], ac.w)
    dec i

proc tmRange(ac: ACtx; t: TM): Iv =
  ivAdd(ac.polyRange(t.c, 0), ivMul(t.r, ac.sPow(t.c.len), ac.w), ac.w)

proc tmLower(ac: ACtx; t: TM; m: int): TM =
  if m >= t.c.len: return t
  TM(c: t.c[0 ..< m],
     r: ivAdd(ac.polyRange(t.c, m), ivMul(t.r, ac.sPow(t.c.len - m), ac.w), ac.w))

proc tmAdd(ac: ACtx; a, b: TM): TM =
  let m = min(a.c.len, b.c.len)
  let x = ac.tmLower(a, m)
  let y = ac.tmLower(b, m)
  result = TM(c: newSeq[Iv](m), r: ivAdd(x.r, y.r, ac.w))
  for i in 0 ..< m: result.c[i] = ivAdd(x.c[i], y.c[i], ac.w)

proc tmNeg(t: TM): TM =
  result = TM(c: newSeq[Iv](t.c.len), r: ivNeg(t.r))
  for i, c in t.c: result.c[i] = ivNeg(c)

proc tmScale(ac: ACtx; t: TM; k: Iv): TM =
  result = TM(c: newSeq[Iv](t.c.len), r: ivMul(t.r, k, ac.w))
  for i, c in t.c: result.c[i] = ivMul(c, k, ac.w)

proc tmMul(ac: ACtx; a, b: TM): TM =
  let ma = a.c.len
  let mb = b.c.len
  let va = pval(a)
  let vb = pval(b)
  proc sat(x, y: int): int = (if x >= infK or y >= infK: infK else: x + y)
  let m = min(ac.n, min(sat(ma, vb), min(sat(mb, va), ma + mb)))
  let w = ac.w
  result = TM(c: zerosIv(m), r: ivI(0))
  var over = ivI(0)
  for i in 0 ..< ma:
    if ivZ(a.c[i]): continue
    for j in 0 ..< mb:
      if ivZ(b.c[j]): continue
      let p = ivMul(a.c[i], b.c[j], w)
      if i + j < m: result.c[i + j] = ivAdd(result.c[i + j], p, w)
      else: over = ivAdd(over, ivMul(p, ac.sPow(i + j - m), w), w)
  if not ivZ(a.r) and vb < infK:
    over = ivAdd(over, ivMul(ivMul(a.r, ac.sPow(ma + vb - m), w), ac.polyRange(b.c, vb), w), w)
  if not ivZ(b.r) and va < infK:
    over = ivAdd(over, ivMul(ivMul(b.r, ac.sPow(mb + va - m), w), ac.polyRange(a.c, va), w), w)
  if not ivZ(a.r) and not ivZ(b.r):
    over = ivAdd(over, ivMul(ivMul(a.r, b.r, w), ac.sPow(ma + mb - m), w), w)
  result.r = over

proc tmPowInt(ac: ACtx; t: TM; k: int): TM =
  result = ac.tmConst(ivI(1))
  var b = t
  var e = k
  while e > 0:
    if (e and 1) == 1: result = ac.tmMul(result, b)
    e = e shr 1
    if e > 0: b = ac.tmMul(b, b)

proc tmShiftUp(ac: ACtx; t: TM; k: int): TM =
  if k == 0: return t
  let m0 = t.c.len
  let m = min(ac.n, m0 + k)
  result = TM(c: zerosIv(m), r: ivI(0))
  var over = ivMul(t.r, ac.sPow(m0 + k - m), ac.w)
  for i in 0 ..< m0:
    if i + k < m: result.c[i + k] = t.c[i]
    elif not ivZ(t.c[i]): over = ivAdd(over, ivMul(t.c[i], ac.sPow(i + k - m), ac.w), ac.w)
  result.r = over

proc tmShiftDown(t: TM; k: int): TM =
  TM(c: t.c[k .. ^1], r: t.r)

proc tmCompose(ac: ACtx; t: TM; f: proc (x: TS): TS): TM =
  let w = ac.w
  let m = t.c.len
  let R = ac.tmRange(t)
  if m == 0:
    return TM(c: @[], r: f(tsC(R, 0))[0])
  let a0 = t.c[0]
  let sum = addExact(a0.lo, a0.hi)
  let mid = norm(Dy(m: sum.m, e: sum.e - 1))
  var x = t
  x.c[0] = ivSub(a0, iv(mid), w)
  if a0.lo == a0.hi: x.c[0] = ivI(0)
  let Rx = ac.tmRange(x)
  let fp = f(tsVar(iv(mid), m))
  let fr = f(tsVar(ivAdd(iv(mid), ivHull(ivI(0), Rx), w), m))
  var res = ac.tmConst(fp[m - 1])
  var k = m - 2
  while k >= 0:
    res = ac.tmAdd(ac.tmMul(res, x), ac.tmConst(fp[k]))
    dec k
  ac.tmAdd(res, ac.tmScale(ac.tmPowInt(x, m), fr[m]))

proc strip(b: ABlock; keep: var bool): ABlock =
  keep = true
  let v = pval(b.t)
  if v >= infK:
    if ivZ(b.t.r):
      keep = false
      return b
    return ABlock(g: b.g + ri(int64(b.t.c.len)), j: b.j, t: TM(c: @[], r: b.t.r))
  if v == 0: return b
  ABlock(g: b.g + ri(int64(v)), j: b.j, t: tmShiftDown(b.t, v))

proc normalize(ac: ACtx; a: ATM): ATM =
  var bs: seq[ABlock]
  for b in a:
    var keep: bool
    let s = strip(b, keep)
    if keep: bs.add s
  var merged = true
  while merged:
    merged = false
    block search:
      for i in 0 ..< bs.len:
        for k in i + 1 ..< bs.len:
          if bs[i].j == bs[k].j and (bs[i].g - bs[k].g).isInt:
            var lo = i
            var hi = k
            if cmpR(bs[i].g, bs[k].g) > 0: swap(lo, hi)
            let d = ratInt(bs[hi].g - bs[lo].g)
            let nb = ABlock(g: bs[lo].g, j: bs[lo].j,
                            t: ac.tmAdd(bs[lo].t, ac.tmShiftUp(bs[hi].t, d)))
            var rest: seq[ABlock]
            for q in 0 ..< bs.len:
              if q != i and q != k: rest.add bs[q]
            var keep: bool
            let s = strip(nb, keep)
            if keep: rest.add s
            bs = rest
            merged = true
            break search
  bs.sort(proc (x, y: ABlock): int =
    if x.j != y.j: return cmp(y.j, x.j)
    cmpR(x.g, y.g))
  bs

proc aConst(ac: ACtx; c: Iv): ATM =
  if ivZ(c): return @[]
  @[ABlock(g: ri(0), j: 0, t: ac.tmConst(c))]

proc aAdd(ac: ACtx; a, b: ATM): ATM = ac.normalize(a & b)

proc aNeg(a: ATM): ATM =
  for b in a: result.add ABlock(g: b.g, j: b.j, t: tmNeg(b.t))

proc aMul(ac: ACtx; a, b: ATM): ATM =
  var r: ATM
  for x in a:
    for y in b:
      r.add ABlock(g: x.g + y.g, j: x.j + y.j, t: ac.tmMul(x.t, y.t))
  ac.normalize(r)

proc single(ac: ACtx; a: ATM; what: string): ABlock =
  if a.len == 0: ac.atmUndefined(what & " of 0")
  if a.len > 1:
    ac.atmNo("the body has " & what & " of a sum whose terms grow at different rates there")
  let b = a[0]
  if b.t.c.len == 0: ac.atmNo("the body has " & what & " of something whose size there is not known")
  if contains0(b.t.c[0]):
    ac.atmNo("the body has " & what & " of something that may be 0 there (a coefficient not " &
             "told apart from 0)")
  if contains0(ac.tmRange(b.t)): shrink()
  b

proc blockSign(ac: ACtx; b: ABlock): int =
  let s = qSign(ac.tmRange(b.t))
  if s == 0: shrink()
  if b.j mod 2 == 1: -s else: s

proc isPolar(b: ABlock): bool =
  b.g.sgn < 0 or (b.g.isZero and b.j > 0)

proc isRegular(a: ATM): bool =
  a.len == 0 or (a.len == 1 and a[0].j == 0 and a[0].g.isInt and a[0].g.sgn >= 0)

proc regularTM(ac: ACtx; a: ATM): TM =
  if a.len == 0: return ac.tmConst(ivI(0))
  ac.tmShiftUp(a[0].t, ratInt(a[0].g))

proc lnhIv(ac: ACtx): Iv = ivMul(ivI(int64(-ac.hk)), ivLn(ivI(2), ac.w), ac.w)

proc supPowLog(ac: ACtx; d: Rat; j: int): Dy =
  let w = ac.w
  let dI = ratIv(d, w)
  let lnh = ac.lnhIv
  let al = ivNeg(lnh)
  let hd = if d.isZero: ivI(1) else: ivExp(ivMul(dI, lnh, w), w)
  if j <= 0:
    var p = hd
    for _ in 1 .. -j: p = ivDiv(p, al, w)
    return p.hi
  let edge = ivDiv(ivI(int64(-j)), dI, w)
  if cmpDy(lnh.hi, edge.lo) <= 0:
    var p = hd
    for _ in 1 .. j: p = ivMul(p, al, w)
    return p.hi
  ivExp(ivMul(ivI(int64(j)), ivSub(ivLn(ivDiv(ivI(int64(j)), dI, w), w), ivI(1), w), w), w).hi

proc limitCompose(ac: ACtx; a: ATM; f: proc (x: TS): TS; what: string): ATM =
  let w = ac.w
  var c = ivI(0)
  var rest: ATM
  for b in a:
    if isPolar(b): ac.atmNo("the body has " & what & " of something not bounded there")
    if b.g.isZero:
      if b.t.c.len == 0: ac.atmNo("the body has " & what & " of something whose value there is not known")
      c = b.t.c[0]
      var t = b.t
      t.c[0] = ivI(0)
      rest.add ABlock(g: b.g, j: 0, t: t)
    else: rest.add b
  rest = ac.normalize(rest)
  if rest.len == 0: return ac.aConst(f(tsC(c, 0))[0])
  var gmin = rest[0].g
  var J = rest[0].j
  for b in rest:
    let k = cmpR(b.g, gmin)
    if k < 0 or (k == 0 and b.j > J):
      gmin = b.g
      J = b.j
  var Mp = ivI(0)
  var Mt = ivI(0)
  for b in rest:
    let m = iv(ivAbsMax(ac.tmRange(b.t)))
    Mp = ivAdd(Mp, ivMul(m, iv(ac.supPowLog(b.g - gmin, b.j - J)), w), w)
    Mt = ivAdd(Mt, ivMul(m, iv(ac.supPowLog(b.g, b.j)), w), w)
  let K = max(2, min(3 * ac.n, int(floorR(ri(int64(ac.n)) / gmin).toInt64) + 1))
  let fp = f(tsVar(c, K))
  let fr = f(tsVar(ivAdd(c, Iv(lo: -Mt.hi, hi: Mt.hi), w), K))
  var res = ac.aConst(fp[K - 1])
  var k = K - 2
  while k >= 0:
    res = ac.aAdd(ac.aMul(res, rest), ac.aConst(fp[k]))
    dec k
  var mk = ivI(1)
  for _ in 1 .. K: mk = ivMul(mk, Mp, w)
  let bound = ivMul(fr[K], Iv(lo: -mk.hi, hi: mk.hi), w)
  ac.aAdd(res, @[ABlock(g: gmin * ri(int64(K)), j: J * K, t: TM(c: @[], r: bound))])

proc compose(ac: ACtx; a: ATM; f: proc (x: TS): TS; what: string): ATM =
  if isRegular(a):
    return ac.normalize(@[ABlock(g: ri(0), j: 0, t: ac.tmCompose(ac.regularTM(a), f))])
  ac.limitCompose(a, f, what)

proc invTS(w: int): proc (x: TS): TS =
  result = proc (x: TS): TS = tsDiv(tsC(ivI(1), x.len - 1), x, w)

proc powTS(q: Iv; w: int): proc (x: TS): TS =
  result = proc (x: TS): TS = tsExp(tsScale(tsLn(x, w), q, w), w)

proc lnTS(w: int): proc (x: TS): TS =
  result = proc (x: TS): TS = tsLn(x, w)

proc dominant(ac: ACtx; a: ATM; what: string; E: var ATM): ABlock =
  if a.len == 0: ac.atmUndefined(what & " of 0")
  var d = 0
  for i in 1 ..< a.len:
    let k = cmpR(a[i].g, a[d].g)
    if k < 0 or (k == 0 and a[i].j > a[d].j): d = i
  let D = ac.single(@[a[d]], what)
  let w = ac.w
  let inv = ac.tmCompose(D.t, invTS(w))
  E = @[]
  for i, b in a:
    if i == d: continue
    if b.j < D.j:
      ac.atmNo("the body has " & what & " of a sum led by a logarithm of " & quadVar)
    E.add ABlock(g: b.g - D.g, j: b.j - D.j, t: ac.tmMul(b.t, inv))
  E = ac.normalize(E)
  D

proc aInv(ac: ACtx; a: ATM): ATM =
  let w = ac.w
  if a.len <= 1:
    let b = ac.single(a, "a quotient")
    if b.j != 0: ac.atmNo("the body divides by a logarithm of " & quadVar)
    return @[ABlock(g: -b.g, j: 0, t: ac.tmCompose(b.t, invTS(w)))]
  var E: ATM
  let D = ac.dominant(a, "a quotient", E)
  if D.j != 0: ac.atmNo("the body divides by a logarithm of " & quadVar)
  let one = ac.aConst(ivI(1))
  ac.aMul(@[ABlock(g: -D.g, j: 0, t: ac.tmCompose(D.t, invTS(w)))],
          ac.limitCompose(ac.aAdd(one, E), invTS(w), "a quotient"))

proc aPowRat(ac: ACtx; a: ATM; q: Rat; isRoot: bool): ATM =
  let w = ac.w
  if q.isInt:
    let k = ratInt(q)
    if k == 0: return ac.aConst(ivI(1))
    if k < 0: return ac.aInv(ac.aPowRat(a, -q, isRoot))
    result = ac.aConst(ivI(1))
    var base = a
    var e = k
    while e > 0:
      if (e and 1) == 1: result = ac.aMul(result, base)
      e = e shr 1
      if e > 0: base = ac.aMul(base, base)
    return
  var E: ATM
  let b = if a.len <= 1: ac.single(a, "a power") else: ac.dominant(a, "a power", E)
  if b.j != 0: ac.atmNo("the body has a power that is not whole of a logarithm of " & quadVar)
  var t = b.t
  var neg = false
  if t.c[0].hi.sgn < 0:
    if isRoot and trailingZeros(q.den) == 0:
      neg = true
      t = tmNeg(t)
    elif isRoot: ac.atmUndefined(evenRoot)
    else: ac.atmUndefined(brokenPower)
  let qi = ratIv(q, w)
  var r = ac.tmCompose(t, powTS(qi, w))
  if neg: r = tmNeg(r)
  result = @[ABlock(g: b.g * q, j: 0, t: r)]
  if E.len > 0:
    result = ac.aMul(result, ac.limitCompose(ac.aAdd(ac.aConst(ivI(1)), E), powTS(qi, w), "a power"))

proc aLn(ac: ACtx; a: ATM): ATM =
  var E: ATM
  let b = if a.len <= 1: ac.single(a, "a logarithm") else: ac.dominant(a, "a logarithm", E)
  if b.j != 0: ac.atmNo("the body has a logarithm of a logarithm of " & quadVar)
  if b.t.c[0].hi.sgn < 0: ac.atmUndefined(lowLog)
  let w = ac.w
  var r: ATM
  var one = b.t.c[0].lo == dy(1) and b.t.c[0].hi == dy(1) and ivZ(b.t.r)
  for i in 1 ..< b.t.c.len:
    if not ivZ(b.t.c[i]): one = false
  if not one:
    var lt = ac.tmCompose(b.t, lnTS(w))
    if b.t.c[0].lo == dy(1) and b.t.c[0].hi == dy(1): lt.c[0] = ivI(0)
    r.add ABlock(g: ri(0), j: 0, t: lt)
  if not b.g.isZero:
    r.add ABlock(g: ri(0), j: 1, t: ac.tmConst(ratIv(b.g, w)))
  if E.len > 0:
    r = r & ac.limitCompose(ac.aAdd(ac.aConst(ivI(1)), E), lnTS(w), "a logarithm")
  ac.normalize(r)

proc aExp(ac: ACtx; a: ATM): ATM =
  let w = ac.w
  var polar: seq[int]
  for i, b in a:
    if isPolar(b): polar.add i
  if polar.len == 0:
    return ac.compose(a, proc (x: TS): TS = tsExp(x, w), "an exponential")
  var d = polar[0]
  for i in polar:
    let c = cmpR(a[i].g, a[d].g)
    if c < 0 or (c == 0 and a[i].j > a[d].j): d = i
  let D = a[d]
  if D.j != 0 or D.g.sgn >= 0:
    ac.atmNo("the body has an exponential of a logarithm of " & quadVar)
  if D.t.c.len == 0 or contains0(D.t.c[0]):
    ac.atmNo("the body has an exponential of something whose growth there is not known")
  if D.t.c[0].lo.sgn > 0:
    ac.atmNo("the body has an exponential that grows without bound")
  var Bi = ac.tmRange(D.t)
  for i, b in a:
    if i == d: continue
    let dd = b.g - D.g
    if dd.sgn <= 0: shrink()
    let m = ivAbsMax(ac.tmRange(b.t))
    Bi = ivAdd(Bi, ivMul(Iv(lo: -m, hi: m), iv(ac.supPowLog(dd, b.j)), w), w)
  let B = Bi.hi
  if B.sgn >= 0: shrink()
  let K = iv(-B)
  let kappa = -D.g
  let kI = ratIv(kappa, w)
  let N = ac.n
  let lnh = ac.lnhIv
  let lhs = ivMul(kI, lnh, w)
  let rhs = ivLn(ivDiv(ivMul(K, kI, w), ivI(int64(N)), w), w)
  var C: Dy
  if cmpDy(lhs.hi, rhs.lo) <= 0:
    let hmk = ivExp(ivNeg(ivMul(kI, lnh, w)), w)
    C = ivExp(ivSub(ivMul(ivI(int64(-N)), lnh, w), ivMul(K, hmk, w), w), w).hi
  else:
    let nk = ivDiv(ivI(int64(N)), kI, w)
    let inner = ivSub(ivSub(ivSub(ivLn(ivI(int64(N)), w), ivI(1), w), ivLn(K, w), w), ivLn(kI, w), w)
    C = ivExp(ivMul(nk, inner, w), w).hi
  @[ABlock(g: ri(int64(N)), j: 0, t: TM(c: @[], r: Iv(lo: dy(0), hi: C)))]

proc aSinCos(ac: ACtx; a: ATM; cosine: bool): ATM =
  let w = ac.w
  for b in a:
    if isPolar(b):
      atmOsc = true
      return @[ABlock(g: ri(0), j: 0, t: TM(c: @[], r: Iv(lo: dy(-1), hi: dy(1))))]
  proc f(x: TS): TS =
    let (s, c) = tsSinCos(x, w)
    if cosine: c else: s
  ac.compose(a, f, (if cosine: "a cosine" else: "a sine"))

proc aAtan(ac: ACtx; a: ATM): ATM =
  let w = ac.w
  var polar = false
  for b in a:
    if isPolar(b): polar = true
  let at = proc (x: TS): TS = tsAtan(x, w)
  if not polar: return ac.compose(a, at, "an arctangent")
  var E: ATM
  let sg = ac.blockSign(ac.dominant(a, "an arctangent", E))
  let hp = ivScale2(piIv(w), -1)
  ac.aAdd(ac.aConst(if sg > 0: hp else: ivNeg(hp)), aNeg(ac.compose(ac.aInv(a), at, "an arctangent")))

proc polyQ(x: Lx; c: var seq[Rat]): bool =
  case x.kind
  of lxVar:
    if x.vi != 0: return false
    c = @[ri(0), ri(1)]
    true
  of lxConst:
    if not x.c.isRat: return false
    c = @[x.c.ratOf]
    true
  of lxAdd, lxSub:
    var a, b: seq[Rat]
    if not (polyQ(x.k[0], a) and polyQ(x.k[1], b)): return false
    c = newSeq[Rat](max(a.len, b.len))
    for i in 0 ..< c.len:
      let u = if i < a.len: a[i] else: ri(0)
      let v = if i < b.len: b[i] else: ri(0)
      c[i] = if x.kind == lxAdd: u + v else: u - v
    true
  of lxNeg:
    var a: seq[Rat]
    if not polyQ(x.k[0], a): return false
    c = newSeq[Rat](a.len)
    for i in 0 ..< a.len: c[i] = -a[i]
    true
  of lxMul:
    var a, b: seq[Rat]
    if not (polyQ(x.k[0], a) and polyQ(x.k[1], b)): return false
    if a.len + b.len > 66: return false
    c = newSeq[Rat](a.len + b.len - 1)
    for i in 0 ..< c.len: c[i] = ri(0)
    for i in 0 ..< a.len:
      for j in 0 ..< b.len: c[i + j] = c[i + j] + a[i] * b[j]
    true
  of lxDiv:
    var a, b: seq[Rat]
    if not (polyQ(x.k[0], a) and polyQ(x.k[1], b)): return false
    if b.len != 1 or b[0].isZero: return false
    c = newSeq[Rat](a.len)
    for i in 0 ..< a.len: c[i] = a[i] / b[0]
    true
  of lxPow:
    let e = x.k[1]
    if not (e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt): return false
    let r = e.c.ratOf
    if r.sgn < 0 or bitLen(r.num) > 6: return false
    var a: seq[Rat]
    if not polyQ(x.k[0], a): return false
    let k = int(r.num.toInt64)
    if (a.len - 1) * k > 64: return false
    c = @[ri(1)]
    for _ in 1 .. k:
      var nc = newSeq[Rat](c.len + a.len - 1)
      for i in 0 ..< nc.len: nc[i] = ri(0)
      for i in 0 ..< c.len:
        for j in 0 ..< a.len: nc[i + j] = nc[i + j] + c[i] * a[j]
      c = nc
    true
  else: false

proc polyAtm(ac: ACtx; c0: seq[Rat]): ATM =
  var c = c0
  while c.len > 0 and c[^1].isZero: c.setLen(c.len - 1)
  if c.len == 0: return @[]
  let w = ac.w
  let d = c.len - 1
  var coef: seq[Iv]
  case ac.kind
  of ekLeft, ekRight:
    let sgn = if ac.kind == ekRight: -1 else: 1
    if ac.at.isRat:
      let p = ac.at.ratOf
      for i in 0 .. d:
        var s = ri(0)
        var binom = ri(1)
        var pp = ri(1)
        for k in i .. d:
          s = s + c[k] * binom * pp
          binom = binom * ri(int64(k + 1)) / ri(int64(k + 1 - i))
          pp = pp * p
        if sgn < 0 and i mod 2 == 1: s = -s
        coef.add (if s.isZero: ivI(0) else: ratIv(s, w))
    else:
      let p = ac.at
      for i in 0 .. d:
        var s = cZero()
        var binom = ri(1)
        var pp = cOne()
        for k in i .. d:
          s = cAdd(s, cMul(cRat(c[k] * binom), pp))
          binom = binom * ri(int64(k + 1)) / ri(int64(k + 1 - i))
          pp = cMul(pp, p)
        if sgn < 0 and i mod 2 == 1: s = cNeg(s)
        coef.add (if cSign(s) == 0: ivI(0) else: evalCst(s, w))
    var t = TM(c: zerosIv(max(ac.n, coef.len)), r: ivI(0))
    for i, v in coef: t.c[i] = v
    return ac.normalize(@[ABlock(g: ri(0), j: 0, t: ac.tmLower(t, ac.n))])
  of ekPosInf, ekNegInf:
    var t = TM(c: zerosIv(max(ac.n, d + 1)), r: ivI(0))
    for i in 0 .. d:
      var v = c[d - i]
      if ac.kind == ekNegInf and (d - i) mod 2 == 1: v = -v
      t.c[i] = if v.isZero: ivI(0) else: ratIv(v, w)
    return ac.normalize(@[ABlock(g: ri(int64(-d)), j: 0, t: ac.tmLower(t, ac.n))])

proc lxHasVar(x: Lx): bool =
  if x.isNil: return false
  if x.kind == lxVar: return true
  for k in x.k:
    if lxHasVar(k): return true
  if x.kind == lxCases:
    proc lc(c: Lc): bool =
      case c.kind
      of lcRel: lxHasVar(c.l) or lxHasVar(c.r)
      of lcNot: lc(c.a)
      of lcAnd, lcOr, lcXor: lc(c.a) or lc(c.b)
      else: false
    for c in x.conds:
      if lc(c): return true
  false

proc substVar(x: Lx; v: Lx): Lx =
  if x.isNil: return nil
  if x.kind == lxVar: return v
  if x.kind == lxCases: return nil
  new(result)
  result[] = x[]
  result.k = @[]
  for k in x.k:
    let y = substVar(k, v)
    if y.isNil and not k.isNil: return nil
    result.k.add y

proc valueAt(ac: ACtx; x: Lx; z: var bool): bool =
  if ac.kind notin {ekLeft, ekRight}: return false
  let y = substVar(x, lxC(ac.at))
  if y.isNil: return false
  try:
    z = cSign(cstOf(y, quadWhere)) == 0
    true
  except CatchableError:
    false

proc smoothAtm(ac: var ACtx; x: Lx; ok: var bool): ATM =
  ok = false
  if ac.kind in {ekPosInf, ekNegInf} and lxHasVar(x): return
  let w = ac.w
  let n = ac.n
  let h = Iv(lo: dy(0), hi: ac.hPow(1))
  var pt, rg: TS
  var X: Iv
  if ac.kind == ekRight:
    pt = tsC(ac.atIv, n)
    pt[1] = ivI(-1)
    X = ivSub(ac.atIv, h, w)
    rg = tsC(X, n)
    rg[1] = ivI(-1)
  else:
    pt = tsVar(ac.atIv, n)
    X = ivAdd(ac.atIv, h, w)
    rg = tsVar(X, n)
  (hasEndLo, hasEndHi) = (false, false)
  cutIn = X
  hasCut = false
  ac.st.n = n
  try:
    let (p, r) = evTS(x, ac.st, pt, rg, X)
    var t = TM(c: newSeq[Iv](n), r: r[n])
    for i in 0 ..< n: t.c[i] = p[i]
    var z: bool
    if contains0(t.c[0]) and not ivZ(t.c[0]) and ac.valueAt(x, z) and z: t.c[0] = ivI(0)
    ok = true
    return ac.normalize(@[ABlock(g: ri(0), j: 0, t: t)])
  except QuadFail, IvError:
    ok = false

proc atmOf(ac: var ACtx; x: Lx): ATM =
  var pc: seq[Rat]
  if polyQ(x, pc): return ac.polyAtm(pc)
  var ok: bool
  result = ac.smoothAtm(x, ok)
  if ok: return
  template sub(i: int): ATM = ac.atmOf(x.k[i])
  result = case x.kind
  of lxVar:
    let one = if ac.kind == ekNegInf: ivI(-1) else: ivI(1)
    @[ABlock(g: ri(-1), j: 0, t: ac.tmConst(one))]
  of lxConst: ac.aConst(constIv(x, ac.st))
  of lxAdd: ac.aAdd(sub(0), sub(1))
  of lxSub: ac.aAdd(sub(0), aNeg(sub(1)))
  of lxNeg: aNeg(sub(0))
  of lxMul: ac.aMul(sub(0), sub(1))
  of lxDiv:
    let num = sub(0)
    if num.len == 0: default(ATM) else: ac.aMul(num, ac.aInv(sub(1)))
  of lxPow:
    let e = x.k[1]
    var q: Cst
    let known = not lxHasVar(e) and (try: (q = cstOf(e, quadWhere); true) except CatchableError: false)
    if known and q.isRat: ac.aPowRat(sub(0), q.ratOf, false)
    else:
      ac.aExp(ac.aMul(sub(1), ac.aLn(sub(0))))
  of lxRoot: ac.aPowRat(sub(0), rat(toBig(1), toBig(int64(x.rootN))), true)
  of lxAbs:
    let a = sub(0)
    if a.len == 0: default(ATM)
    elif ac.blockSign(ac.single(a, "an absolute value")) > 0: a
    else: aNeg(a)
  of lxFn:
    case x.fn
    of "exp": ac.aExp(sub(0))
    of "ln": ac.aLn(sub(0))
    of "sin": ac.aSinCos(sub(0), false)
    of "cos": ac.aSinCos(sub(0), true)
    of "atan": ac.aAtan(sub(0))
    of "tan", "cot", "sec", "csc":
      let sn = ac.atmOf(lxFnOf("sin", x.k[0]))
      let cs = ac.atmOf(lxFnOf("cos", x.k[0]))
      case x.fn
      of "tan": ac.aMul(sn, ac.aInv(cs))
      of "cot": ac.aMul(cs, ac.aInv(sn))
      of "sec": ac.aInv(cs)
      else: ac.aInv(sn)
    else: ac.atmNo("the body has \\" & x.fn & " of something not smooth there")
  of lxFloor, lxCeil, lxRound:
    let e = case x.kind
            of lxFloor: Iv(lo: dy(-1), hi: dy(0))
            of lxCeil: Iv(lo: dy(0), hi: dy(1))
            else: Iv(lo: Dy(m: toBig(-1), e: -1), hi: Dy(m: toBig(1), e: -1))
    let a = sub(0)
    for b in a:
      if isPolar(b): atmOsc = true
    ac.aAdd(a, @[ABlock(g: ri(0), j: 0, t: TM(c: @[], r: e))])
  else:
    ac.atmNo("the body has a piece or a choice that is not smooth there")

proc intSL(ac: ACtx; mu: Rat; j: int): Iv =
  let w = ac.w
  let e = mu + ri(1)
  let ei = ratIv(e, w)
  let lnh = ivMul(ivI(int64(-ac.hk)), ivLn(ivI(2), w), w)
  let he = if e.isInt and e.num.fitsInt64 and e.num.toInt64 < 100_000:
             iv(ac.hPow(int(e.num.toInt64)))
           else: ivExp(ivMul(ei, lnh, w), w)
  result = ivDiv(he, ei, w)
  var lp = ivI(1)
  for k in 1 .. j:
    lp = ivMul(lp, lnh, w)
    result = ivSub(ivDiv(ivMul(he, lp, w), ei, w), ivMul(ivDiv(ivI(int64(k)), ei, w), result, w), w)

proc ratTex(q: Rat): string =
  if q.isInt: return $q.num
  let s = "\\frac{" & $abs(q.num) & "}{" & $q.den & "}"
  if q.sgn < 0: "-" & s else: s

proc likeText(ac: ACtx; mu: Rat; j: int): string =
  let v = quadVar
  case ac.kind
  of ekLeft, ekRight:
    let base = if ac.atName == "0": (if ac.kind == ekLeft: v else: "(-" & v & ")")
               elif ac.kind == ekLeft: "(" & v & " - " & ac.atName & ")"
               else: "(" & ac.atName & " - " & v & ")"
    result = base & "^{" & ratTex(mu) & "}"
    if j > 0: result &= " \\cdot |\\ln" & base & "|^{" & $j & "}"
  of ekPosInf, ekNegInf:
    let e = -(mu + ri(2))
    let base = if ac.kind == ekPosInf: v else: "|" & v & "|"
    result = if e.isZero: "a constant" else: base & "^{" & ratTex(e) & "}"
    if j > 0: result &= " \\cdot (\\ln " & base & ")^{" & $j & "}"

proc integrateAtm(ac: ACtx; a: ATM): Iv =
  let w = ac.w
  result = ivI(0)
  var divs: seq[(Rat, int, Iv)]
  var rems: seq[(Rat, int)]
  for b in a:
    for i, c in b.t.c:
      if ivZ(c): continue
      let mu = b.g + ri(int64(i))
      if cmpR(mu, ri(-1)) <= 0:
        divs.add (mu, b.j, c)
        continue
      result = ivAdd(result, ivMul(c, ac.intSL(mu, b.j), w), w)
    if not ivZ(b.t.r):
      let mu = b.g + ri(int64(b.t.c.len))
      if cmpR(mu, ri(-1)) <= 0:
        rems.add (mu, b.j)
        continue
      result = ivAdd(result, ivMul(b.t.r, ac.intSL(mu, b.j), w), w)
  if divs.len > 0:
    var d = 0
    for i in 1 ..< divs.len:
      let c = cmpR(divs[i][0], divs[d][0])
      if c < 0 or (c == 0 and divs[i][1] > divs[d][1]): d = i
    let (mu, j, c) = divs[d]
    for (rm, rj) in rems:
      let k = cmpR(rm, mu)
      if k < 0 or (k == 0 and rj >= j):
        ac.atmNo("it could not be settled whether the integral converges: the body may be like " &
                 ac.likeText(mu, j) & ", but no closer bound of the rest is found")
    if contains0(c):
      ac.atmNo("it could not be settled whether the integral converges: the body may be like " &
               ac.likeText(mu, j) & " (its coefficient could not be told apart from 0)")
    fail("The integral does not converge: near " & ac.endText & " the body is like a number " &
         "times " & ac.likeText(mu, j) & ", whose integral there is not finite (" & quadWhere & ").")
  if rems.len > 0:
    ac.atmNo("no bound of the body is found that falls off fast enough to be integrable " &
             "(an integral that converges only because its parts cancel is worked out where the body is " &
             "a sum of terms g(t) \\sin(w t + f) and g(t) \\cos(w t + f), w and f rational)")

type OscTerm = object
  neg: bool
  g: Lx
  cosine: bool
  om, ph: Rat

const trigNames = ["sin", "cos", "tan", "cot", "sec", "csc"]

proc hasOsc(x: Lx): bool =
  if x.isNil: return false
  if x.kind == lxFn and x.fn in trigNames and lxHasVar(x.k[0]): return true
  if x.kind in {lxFloor, lxCeil, lxRound, lxMod, lxCases} and lxHasVar(x): return true
  for k in x.k:
    if hasOsc(k): return true
  false

proc trigLinear(x: Lx; t: var OscTerm): bool =
  if x.kind != lxFn or x.fn notin ["sin", "cos"]: return false
  var c: seq[Rat]
  if not polyQ(x.k[0], c): return false
  while c.len > 0 and c[^1].isZero: c.setLen(c.len - 1)
  if c.len != 2: return false
  t.ph = c[0]
  t.om = c[1]
  t.cosine = x.fn == "cos"
  true

proc oscSplit(x: Lx; neg: bool; terms: var seq[OscTerm]; rest: var seq[(bool, Lx)]): bool =
  case x.kind
  of lxAdd: oscSplit(x.k[0], neg, terms, rest) and oscSplit(x.k[1], neg, terms, rest)
  of lxSub: oscSplit(x.k[0], neg, terms, rest) and oscSplit(x.k[1], not neg, terms, rest)
  of lxNeg: oscSplit(x.k[0], not neg, terms, rest)
  else:
    if not hasOsc(x):
      rest.add (neg, x)
      return true
    proc isSum(y: Lx): bool = y.kind in {lxAdd, lxSub, lxNeg} and hasOsc(y)
    if x.kind == lxDiv and isSum(x.k[0]):
      let a = x.k[0]
      if a.kind == lxNeg: return oscSplit(lx2(lxDiv, a.k[0], x.k[1]), not neg, terms, rest)
      return oscSplit(lx2(lxDiv, a.k[0], x.k[1]), neg, terms, rest) and
             oscSplit(lx2(lxDiv, a.k[1], x.k[1]), (if a.kind == lxSub: not neg else: neg), terms, rest)
    if x.kind == lxMul and (isSum(x.k[0]) or isSum(x.k[1])):
      let (sm, o, left) = if isSum(x.k[0]): (x.k[0], x.k[1], true) else: (x.k[1], x.k[0], false)
      proc mk(y: Lx): Lx = (if left: lx2(lxMul, y, o) else: lx2(lxMul, o, y))
      if sm.kind == lxNeg: return oscSplit(mk(sm.k[0]), not neg, terms, rest)
      return oscSplit(mk(sm.k[0]), neg, terms, rest) and
             oscSplit(mk(sm.k[1]), (if sm.kind == lxSub: not neg else: neg), terms, rest)
    var t = OscTerm(neg: neg)
    var found = false
    var num, den: Lx
    proc factors(y: Lx; inDen: bool): bool =
      case y.kind
      of lxMul: factors(y.k[0], inDen) and factors(y.k[1], inDen)
      of lxDiv: factors(y.k[0], inDen) and factors(y.k[1], not inDen)
      of lxNeg:
        t.neg = not t.neg
        factors(y.k[0], inDen)
      else:
        if hasOsc(y):
          if inDen or found or not trigLinear(y, t): return false
          found = true
          return true
        if inDen: den = (if den.isNil: y else: lx2(lxMul, den, y))
        else: num = (if num.isNil: y else: lx2(lxMul, num, y))
        true
    if not factors(x, false) or not found: return false
    t.g = if num.isNil and den.isNil: nil
          elif den.isNil: num
          else: lx2(lxDiv, (if num.isNil: lxC(cInt(1)) else: num), den)
    terms.add t
    true

proc oscTail(ac: var ACtx; terms: seq[OscTerm]): Iv =
  let w = ac.w
  if ac.hk > 14:
    ac.atmNo("the body turns without end, and its terms fall below the precision only far out")
  let hk = ac.hk
  let T = Iv(lo: Dy(m: toBig(1), e: hk), hi: Dy(m: toBig(1), e: hk))
  let target = Dy(m: toBig(1), e: -(w + 8))
  let ln2 = ivLn(ivI(2), w)
  result = ivI(0)
  for t0 in terms:
    let t = t0
    let cosine = t.cosine
    let gA = if t.g.isNil: ac.aConst(ivI(1)) else: ac.atmOf(t.g)
    let omI = ratIv(t.om, w)
    let theta = ivAdd(ivMul(omI, T, w), ratIv(t.ph, w), w)
    let C = ivCos(theta, w)
    let Sn = ivSin(theta, w)
    var part = ivI(0)
    proc jOf(pr: Rat): Iv =
      let pI = ratIv(pr, w)
      let tp = if pr.isInt and pr.num.fitsInt64: iv(Dy(m: toBig(1), e: -hk * int(pr.num.toInt64)))
               else: ivExp(ivNeg(ivMul(ivMul(pI, ivI(int64(hk)), w), ln2, w)), w)
      var a = ivMul(ivDiv(ivI(1), omI, w), tp, w)
      var sre = ivI(0)
      var sim = ivI(0)
      var k = 0
      while true:
        case (k + 1) mod 4
        of 0: sre = ivAdd(sre, a, w)
        of 1: sim = ivSub(sim, a, w)
        of 2: sre = ivSub(sre, a, w)
        else: sim = ivAdd(sim, a, w)
        let pk = ivAdd(pI, ivI(int64(k)), w)
        let ratio = ivDiv(pk, ivMul(omI, T, w), w)
        let nxt = ivMul(a, ratio, w)
        inc k
        let mag = ivAbsMax(nxt)
        if cmpDy(mag, target) < 0:
          let rb = ivAbsMax(ivDiv(ivMul(ivMul(nxt, omI, w), T, w), ivAdd(pI, ivI(int64(k - 1)), w), w))
          let r = Iv(lo: -rb, hi: rb)
          let re = ivNeg(ivSub(ivMul(C, sre, w), ivMul(Sn, sim, w), w))
          let im = ivNeg(ivAdd(ivMul(Sn, sre, w), ivMul(C, sim, w), w))
          return ivAdd(if cosine: re else: im, r, w)
        if cmpDy(ivAbsMax(ratio), Dy(m: toBig(1), e: -1)) > 0 or k > 4000:
          shrink()
        a = nxt
    for b in gA:
      if b.j != 0:
        ac.atmNo("the body turns without end and falls off like a logarithm times a power")
      for i, c in b.t.c:
        if ivZ(c): continue
        let pr = b.g + ri(int64(i))
        if cmpR(pr, ri(0)) <= 0:
          if contains0(c):
            ac.atmNo("it could not be settled whether the integral converges: the body turns without end, " &
                     "and part of it may not fall off (its coefficient could not be told apart from 0)")
          fail("The integral does not converge: near " & ac.endText & " the body turns without " &
               "end and does not fall off (it is like a number times " &
               (if t.cosine: "\\cos" else: "\\sin") & " of the variable" &
               (if pr.isZero: "" else: " times " & ac.likeText(pr - ri(2), 0)) & ") (" &
               quadWhere & ").")
        part = ivAdd(part, ivMul(c, jOf(pr), w), w)
      if not ivZ(b.t.r):
        let mm = b.g + ri(int64(b.t.c.len))
        if cmpR(mm, ri(1)) <= 0:
          ac.atmNo("no bound of the body's rest is found that falls off fast enough")
        let mI = ratIv(mm, w)
        let e1 = ivNeg(ivMul(ivMul(ivSub(mI, ivI(1), w), ivI(int64(ac.hk)), w), ln2, w))
        let rb = ivAbsMax(ivDiv(ivMul(iv(ivAbsMax(b.t.r)), ivExp(e1, w), w), ivSub(mI, ivI(1), w), w))
        part = ivAdd(part, Iv(lo: -rb, hi: rb), w)
    result = ivAdd(result, (if t.neg: ivNeg(part) else: part), w)

proc expArg(x: Lx; u: var Lx): bool =
  if x.kind == lxFn and x.fn == "exp":
    u = x.k[0]
    return true
  if x.kind == lxPow and x.k[0].kind == lxConst and cEq(x.k[0].c, cE()):
    u = x.k[1]
    return true
  false

proc slopeOf(u: Lx; a: var Rat): bool =
  var c: seq[Rat]
  if not polyQ(u, c): return false
  while c.len > 0 and c[^1].isZero: c.setLen(c.len - 1)
  if c.len != 2: return false
  a = c[1]
  true

proc termsOf(x: Lx; neg: bool; acc: var seq[(bool, Lx)]) =
  case x.kind
  of lxAdd:
    termsOf(x.k[0], neg, acc)
    termsOf(x.k[1], neg, acc)
  of lxSub:
    termsOf(x.k[0], neg, acc)
    termsOf(x.k[1], not neg, acc)
  of lxNeg: termsOf(x.k[0], not neg, acc)
  else: acc.add (neg, x)

proc growsIn(term: Lx; dir: int; a: var Rat; u: var Lx): bool =
  case term.kind
  of lxMul:
    var a1, a2: Rat
    var u1, u2: Lx
    let g1 = growsIn(term.k[0], dir, a1, u1)
    let g2 = growsIn(term.k[1], dir, a2, u2)
    if g1 and (not g2 or cmpR(a1 * ri(int64(dir)), a2 * ri(int64(dir))) >= 0):
      (a, u) = (a1, u1)
      return true
    if g2:
      (a, u) = (a2, u2)
      return true
    false
  of lxDiv: growsIn(term.k[0], dir, a, u)
  of lxNeg: growsIn(term.k[0], dir, a, u)
  else:
    var v: Lx
    var sl: Rat
    if expArg(term, v) and slopeOf(v, sl) and (sl * ri(int64(dir))).sgn > 0:
      (a, u) = (sl, v)
      return true
    false

proc dropExp(term: Lx; u, ustar: Lx): Lx =
  case term.kind
  of lxMul:
    var v: Lx
    if expArg(term.k[0], v) and v == u: return lx2(lxMul, dropExp(term.k[0], u, ustar), term.k[1])
    if expArg(term.k[1], v) and v == u: return lx2(lxMul, term.k[0], dropExp(term.k[1], u, ustar))
    var a: Rat
    var w: Lx
    if growsIn(term.k[0], 1, a, w) and w == u or growsIn(term.k[0], -1, a, w) and w == u:
      return lx2(lxMul, dropExp(term.k[0], u, ustar), term.k[1])
    lx2(lxMul, term.k[0], dropExp(term.k[1], u, ustar))
  of lxDiv: lx2(lxDiv, dropExp(term.k[0], u, ustar), term.k[1])
  of lxNeg: Lx(kind: lxNeg, k: @[dropExp(term.k[0], u, ustar)])
  else:
    let d = lx2(lxSub, u, ustar)
    var c: seq[Rat]
    if polyQ(d, c):
      while c.len > 0 and c[^1].isZero: c.setLen(c.len - 1)
      if c.len == 0: return lxC(cInt(1))
    lxFnOf("exp", d)

proc fallOff(x: Lx; dir: int): Lx =
  if x.isNil: return nil
  new(result)
  result[] = x[]
  result.k = @[]
  for k in x.k: result.k.add fallOff(k, dir)
  if result.kind != lxDiv: return
  var terms: seq[(bool, Lx)]
  termsOf(result.k[1], false, terms)
  var best = -1
  var bestA: Rat
  var bestU: Lx
  for i, (ng, t) in terms:
    var a: Rat
    var u: Lx
    if growsIn(t, dir, a, u) and (best < 0 or cmpR(a * ri(int64(dir)), bestA * ri(int64(dir))) > 0):
      (best, bestA, bestU) = (i, a, u)
  if best < 0: return
  let back = lxFnOf("exp", Lx(kind: lxNeg, k: @[bestU]))
  var den: Lx
  for (ng, t) in terms:
    var a: Rat
    var u: Lx
    let nt = if growsIn(t, dir, a, u): dropExp(t, u, bestU) else: lx2(lxMul, t, back)
    let st = if ng: Lx(kind: lxNeg, k: @[nt]) else: nt
    den = if den.isNil: st else: lx2(lxAdd, den, st)
  result = lx2(lxDiv, lx2(lxMul, result.k[0], back), den)

proc endPiece(body: Lx; kind: EndKind; at: Cst; atName: string; p, n, hk: int): Iv =
  let w = p + 32
  var ac = ACtx(n: n, w: w, hk: hk, kind: kind, at: at, atName: atName, st: QSt(n: n, w: w))
  if kind in {ekLeft, ekRight}: ac.atIv = evalCst(at, w)
  let body = if kind == ekPosInf: fallOff(body, 1)
             elif kind == ekNegInf: fallOff(body, -1)
             else: body
  if kind in {ekPosInf, ekNegInf} and hasOsc(body):
    let b = if kind == ekPosInf: body else: substVar(body, Lx(kind: lxNeg, k: @[Lx(kind: lxVar)]))
    var terms: seq[OscTerm]
    var rest: seq[(bool, Lx)]
    if b != nil and oscSplit(b, false, terms, rest) and terms.len > 0:
      var ap = ACtx(n: n, w: w, hk: hk, kind: ekPosInf, at: at, atName: atName,
                    st: QSt(n: n, w: w))
      if kind == ekNegInf: ap.kind = ekNegInf
      ap.kind = ekPosInf
      result = ap.oscTail(terms)
      for (ng, r) in rest:
        var a = ap.atmOf(r)
        a = ap.aMul(a, @[ABlock(g: ri(-2), j: 0, t: ap.tmConst(ivI(1)))])
        let v = ap.integrateAtm(a)
        result = ivAdd(result, (if ng: ivNeg(v) else: v), w)
      return
  var a = ac.atmOf(body)
  if kind in {ekPosInf, ekNegInf}:
    a = ac.aMul(a, @[ABlock(g: ri(-2), j: 0, t: ac.tmConst(ivI(1)))])
  ac.integrateAtm(a)

proc ratRoots(c0: seq[Rat]; acc: var seq[Rat]) =
  var c = c0
  while c.len > 0 and c[^1].isZero: c.setLen(c.len - 1)
  if c.len <= 1: return
  proc gcdB(a0, b0: BigInt): BigInt =
    var x = abs(a0)
    var y = abs(b0)
    while not y.isZero:
      let r = divmod(x, y).r
      x = y
      y = r
    x
  var l = toBig(1)
  for q in c:
    l = divmod(l * q.den, gcdB(l, q.den)).q
  var a: seq[BigInt]
  for q in c: a.add q.num * divmod(l, q.den).q
  while a.len > 1 and a[0].isZero:
    if ri(0) notin acc: acc.add ri(0)
    a.delete(0)
  if a.len <= 1: return
  let a0 = abs(a[0])
  let ad = abs(a[^1])
  if bitLen(a0) > 40 or bitLen(ad) > 40: return
  proc divisors(x: BigInt): seq[int64] =
    let v = x.toInt64
    var i = 1'i64
    while i * i <= v:
      if v mod i == 0:
        result.add i
        if i != v div i: result.add v div i
      inc i
      if result.len > 4000: break
  let ps = divisors(a0)
  let qs = divisors(ad)
  if ps.len * qs.len > 200_000: return
  for pp in ps:
    for qq in qs:
      for sg in [1'i64, -1'i64]:
        let r = rat(toBig(sg * pp), toBig(qq))
        var v = ri(0)
        var k = c.len - 1
        while k >= 0:
          v = v * r + c[k]
          dec k
        if v.isZero and r notin acc: acc.add r

proc zerosOf(x: Lx; acc: var seq[Rat]) =
  case x.kind
  of lxAbs, lxNeg: zerosOf(x.k[0], acc)
  of lxMul:
    zerosOf(x.k[0], acc)
    zerosOf(x.k[1], acc)
  of lxPow:
    let e = x.k[1]
    if e.kind == lxConst and e.c.isRat and e.c.ratOf.sgn > 0: zerosOf(x.k[0], acc)
    else:
      var c: seq[Rat]
      if polyQ(x, c): ratRoots(c, acc)
  else:
    var c: seq[Rat]
    if polyQ(x, c): ratRoots(c, acc)

proc polesOf(x: Lx; acc: var seq[Rat]) =
  if x.isNil: return
  case x.kind
  of lxDiv: zerosOf(x.k[1], acc)
  of lxRoot: zerosOf(x.k[0], acc)
  of lxPow:
    let e = x.k[1]
    if not (e.kind == lxConst and e.c.isRat and e.c.ratOf.isInt and e.c.ratOf.sgn >= 0):
      zerosOf(x.k[0], acc)
  of lxFn:
    if x.fn in ["ln", "cot", "csc"]: zerosOf(x.k[0], acc)
  else: discard
  for k in x.k: polesOf(k, acc)

proc cmpEnd(a, b: IEnd): int =
  if a.inf != 0 or b.inf != 0: return cmp(a.inf, b.inf)
  cCmp(a.c, b.c)

proc improperValue(body: Lx; a0, b0: IEnd): Value =
  var a = a0
  var b = b0
  let order = cmpEnd(a, b)
  if order == 0:
    if a.inf == 0: return newFloat(0.0)
    fail("An integral from \\infty to \\infty has no length to be over (" & quadWhere & ").")
  let flip = order > 0
  if flip: swap(a, b)
  var cand: seq[Rat]
  polesOf(body, cand)
  var pts = @[a]
  var inner: seq[Rat]
  for r in cand:
    let rc = cRat(r)
    if (a.inf < 0 or cCmp(a.c, rc) < 0) and (b.inf > 0 or cCmp(rc, b.c) < 0): inner.add r
  inner.sort(cmpR)
  for r in inner: pts.add IEnd(inf: 0, c: cRat(r), name: ratTex(r))
  pts.add b
  let nparts = pts.len - 1
  var target = Dy(m: toBig(1), e: -64)
  var relative = false
  for p in [96, 192, 384, 768, 1536, 3072]:
    let n = (if p <= 96: 24 elif p <= 192: 32 elif p <= 384: 48 else: 64)
    let w = p + 32
    var bits = 0
    while (1 shl bits) < 3 * nparts: inc bits
    let share = Dy(m: target.m, e: target.e - bits)
    var total = ivI(0)
    for k in 0 ..< nparts:
      let P = pts[k]
      let Q = pts[k + 1]
      var hk = max(6, (p + 32) div n + 2)
      if P.inf == 0 and Q.inf == 0:
        let len = evalCst(cSub(Q.c, P.c), 64)
        hk = max(hk, 3 - mag(len.lo) + 1)
      var tk = max(7, (p + 32) div n + 2)
      for E in [P, Q]:
        if E.inf == 0:
          let v = evalCst(E.c, 64)
          tk = max(tk, max(mag(v.lo), mag(v.hi)) + 3)
      proc piece(kind: EndKind; E: IEnd; kk: var int): Iv =
        var tries = 0
        while true:
          var ok = true
          var r: Iv
          atmOsc = false
          try:
            r = endPiece(body, kind, E.c, E.name, p, n, kk)
          except AtmShrink, QuadFail, IvError:
            ok = false
          if ok:
            let wd = norm(addExact(r.hi, -r.lo))
            if cmpDy(wd, share) <= 0 or tries >= 12: return r
            if atmOsc:
              var ac = ACtx(kind: kind, atName: E.name)
              ac.atmNo("the body turns or steps without end and falls off too slowly to be " &
                       "bounded closely enough (a body that turns there is read as a sum of terms " &
                       "g(t) \\sin(w t + f) and g(t) \\cos(w t + f), w and f rational; one whose " &
                       "steps go on to \\infty without falling off faster than a power is not)")
          inc tries
          if tries > 12:
            var ac = ACtx(kind: kind, atName: E.name)
            ac.atmNo("the body is not bounded closely enough on any piece tried")
          kk += (if ok: 4 else: 2)
      var lo, hi: Iv
      var loC, hiC: Cst
      var hasLoQ, hasHiQ: bool
      var loQ, hiQ: Rat
      if P.inf < 0:
        var kk = tk
        total = ivAdd(total, piece(ekNegInf, P, kk), w)
        loC = cRat(-rat(toBig(1) shl kk, toBig(1)))
      else:
        var kk = hk
        total = ivAdd(total, piece(ekLeft, P, kk), w)
        loC = cAdd(P.c, cRat(rat(toBig(1), toBig(1) shl kk)))
      if Q.inf > 0:
        var kk = tk
        total = ivAdd(total, piece(ekPosInf, Q, kk), w)
        hiC = cRat(rat(toBig(1) shl kk, toBig(1)))
      else:
        var kk = hk
        total = ivAdd(total, piece(ekRight, Q, kk), w)
        hiC = cSub(Q.c, cRat(rat(toBig(1), toBig(1) shl kk)))
      if cCmp(loC, hiC) >= 0:
        var ac = ACtx(kind: ekLeft, atName: P.name)
        ac.atmNo("the pieces at the ends of a part overlap")
      lo = evalCst(loC, w)
      hi = evalCst(hiC, w)
      hasLoQ = loC.isRat
      hasHiQ = hiC.isRat
      loQ = if hasLoQ: loC.ratOf else: ri(0)
      hiQ = if hasHiQ: hiC.ratOf else: ri(0)
      var mid: Iv
      try:
        mid = quadLevel(body, lo, hi, p, share, hasLoQ, hasHiQ, loQ, hiQ)
      except QuadUnbounded as e:
        cannotWorkOut(e.msg)
      total = ivAdd(total, mid, w)
    var r = if flip: ivNeg(total) else: total
    let x1 = toFloatScaled(r.lo.m, r.lo.e)
    let x2 = toFloatScaled(r.hi.m, r.hi.e)
    if cast[uint64](x1) == cast[uint64](x2): return newFloat(x1)
    let tiny = Dy(m: toBig(1), e: -1076)
    if cmpDy(r.lo, -tiny) > 0 and cmpDy(r.hi, tiny) < 0: return newFloat(0.0)
    if contains0(r):
      target = Dy(m: toBig(1), e: -(2 * p - 8))
    else:
      let size = mag(if r.lo.sgn > 0: r.lo else: -r.hi)
      target = Dy(m: toBig(1), e: size - (if relative: 2 * p + 8 else: 64))
      relative = true
  undecided(boundsTooWide(3072))
