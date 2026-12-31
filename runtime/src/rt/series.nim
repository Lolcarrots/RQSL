import std/[algorithm, strutils]
import bignum, exactconst

type
  NeedMore* = object of CatchableError

  LimDomain* = object of CatchableError

  LimNotRead* = object of CatchableError

  Sc* = object
    a*: Cst
    b*: seq[Cst]
    phi*: seq[PT]
    key*: string

  PT* = object
    c*: Cst
    s*: Sc

  Osc* = ref object
    key*: string
    arg*: Ser

  STerm* = object
    c*: Cst
    s*: Sc
    osc*: Osc

  Ser* = object
    t*: seq[STerm]
    hasErr*: bool
    err*: Sc

  SCtx* = ref object
    n*: int
    seqDir*: int
    seqJ*, seqP*: int64

  NeedPeriod* = object of CatchableError
    period*: int64

proc needMore*() {.noreturn.} =
  raise newException(NeedMore, "more terms needed")

proc domain*(msg: string) {.noreturn.} =
  raise newException(LimDomain, msg)

proc notRead*(msg: string) {.noreturn.} =
  raise newException(LimNotRead, msg)

proc phiKey(phi: seq[PT]): string

proc mkSc*(a: Cst; b: seq[Cst]; phi: seq[PT]): Sc =
  var bb = b
  while bb.len > 0 and bb[^1].isZero: bb.setLen(bb.len - 1)
  result = Sc(a: a, b: bb, phi: phi)
  var k = "t^" & a.key
  for i, x in bb:
    if not x.isZero: k.add " L" & $(i + 1) & "^" & x.key
  if phi.len > 0: k.add " e^(" & phiKey(phi) & ")"
  result.key = k

proc phiKey(phi: seq[PT]): string =
  var parts: seq[string]
  for p in phi: parts.add p.c.key & "*" & p.s.key
  parts.join(" + ")

proc scOne*(): Sc = mkSc(cZero(), @[], @[])
proc scT*(a: Cst): Sc = mkSc(a, @[], @[])
proc scL*(k: int): Sc =
  var b = newSeq[Cst](k)
  for i in 0 ..< k: b[i] = cZero()
  b[k - 1] = cOne()
  mkSc(cZero(), b, @[])

proc isOne*(s: Sc): bool = s.a.isZero and s.b.len == 0 and s.phi.len == 0

proc cmpPlain(x, y: Sc): int =
  let c = cCmp(x.a, y.a)
  if c != 0: return (if c < 0: 1 else: -1)
  for i in 0 ..< max(x.b.len, y.b.len):
    let u = if i < x.b.len: x.b[i] else: cZero()
    let v = if i < y.b.len: y.b[i] else: cZero()
    let d = cCmp(u, v)
    if d != 0: return d
  0

proc phiAdd(x, y: seq[PT]; sign: int): seq[PT] =
  var all: seq[PT] = x
  for p in y: all.add PT(c: (if sign < 0: cNeg(p.c) else: p.c), s: p.s)
  all.sort(proc (u, v: PT): int = -cmpPlain(u.s, v.s))
  var i = 0
  while i < all.len:
    var c = all[i].c
    var j = i + 1
    while j < all.len and all[j].s.key == all[i].s.key:
      c = cAdd(c, all[j].c)
      inc j
    if not c.isZero: result.add PT(c: c, s: all[i].s)
    i = j

proc scCmp*(x, y: Sc): int =
  if x.key == y.key: return 0
  if x.phi.len > 0 or y.phi.len > 0:
    let d = phiAdd(x.phi, y.phi, -1)
    if d.len > 0: return cSign(d[0].c)
  cmpPlain(x, y)

proc scMul*(x, y: Sc): Sc =
  var b: seq[Cst]
  for i in 0 ..< max(x.b.len, y.b.len):
    let u = if i < x.b.len: x.b[i] else: cZero()
    let v = if i < y.b.len: y.b[i] else: cZero()
    b.add cAdd(u, v)
  mkSc(cAdd(x.a, y.a), b, (if x.phi.len == 0: y.phi elif y.phi.len == 0: x.phi
                           else: phiAdd(x.phi, y.phi, 1)))

proc scPow*(x: Sc; r: Cst): Sc =
  if r.isZero: return scOne()
  var b: seq[Cst]
  for u in x.b: b.add cMul(u, r)
  var phi: seq[PT]
  for p in x.phi: phi.add PT(c: cMul(p.c, r), s: p.s)
  mkSc(cMul(x.a, r), b, phi)

proc scInv*(x: Sc): Sc = scPow(x, cInt(-1))

proc toZero*(s: Sc): bool = scCmp(s, scOne()) < 0

proc sZero*(): Ser = Ser()
proc isExactZero*(x: Ser): bool = x.t.len == 0 and not x.hasErr

proc sMono*(c: Cst; s: Sc): Ser =
  if c.isZero: return sZero()
  Ser(t: @[STerm(c: c, s: s)])

proc sConst*(c: Cst): Ser = sMono(c, scOne())

proc lead*(x: Ser): Sc =
  if x.t.len > 0: x.t[0].s else: x.err

proc oscKey(o: Osc): string = (if o.isNil: "" else: o.key)

proc maxSc(a: Sc; have: bool; b: Sc): Sc =
  if not have: b
  elif scCmp(b, a) > 0: b
  else: a

proc settle*(terms: seq[STerm]; hasErr: bool; err: Sc; ctx: SCtx): Ser =
  spend(terms.len)
  var ts = terms
  ts.sort(proc (u, v: STerm): int =
    let c = scCmp(u.s, v.s)
    if c != 0: return -c
    cmp(oscKey(u.osc), oscKey(v.osc)))
  var joined: seq[STerm]
  var i = 0
  while i < ts.len:
    var c = ts[i].c
    var j = i + 1
    while j < ts.len and ts[j].s.key == ts[i].s.key and oscKey(ts[j].osc) == oscKey(ts[i].osc):
      c = cAdd(c, ts[j].c)
      inc j
    if not c.isZero: joined.add STerm(c: c, s: ts[i].s, osc: ts[i].osc)
    i = j
  result = Ser(hasErr: hasErr, err: err)
  if joined.len > ctx.n:
    result.err = maxSc(result.err, result.hasErr, joined[ctx.n].s)
    result.hasErr = true
    joined.setLen(ctx.n)
  for t in joined:
    if not result.hasErr or scCmp(t.s, result.err) > 0: result.t.add t

proc add*(x, y: Ser; ctx: SCtx): Ser =
  if x.isExactZero: return y
  if y.isExactZero: return x
  var hasErr = x.hasErr or y.hasErr
  var err = if x.hasErr: x.err else: y.err
  if x.hasErr and y.hasErr: err = maxSc(x.err, true, y.err)
  settle(x.t & y.t, hasErr, err, ctx)

proc neg*(x: Ser): Ser =
  result = x
  for t in result.t.mitems: t.c = cNeg(t.c)

proc sub*(x, y: Ser; ctx: SCtx): Ser = add(x, neg(y), ctx)

proc scaleC*(x: Ser; c: Cst): Ser =
  if c.isZero: return sZero()
  result = x
  for t in result.t.mitems: t.c = cMul(t.c, c)

proc scaleS*(x: Ser; s: Sc): Ser =
  result = x
  for t in result.t.mitems: t.s = scMul(t.s, s)
  if result.hasErr: result.err = scMul(result.err, s)

proc mul*(x, y: Ser; ctx: SCtx): Ser =
  if x.isExactZero or y.isExactZero: return sZero()
  var terms: seq[STerm]
  var hasErr = false
  var err: Sc
  proc addErr(s: Sc) =
    err = maxSc(err, hasErr, s)
    hasErr = true
  for a in x.t:
    for b in y.t:
      let s = scMul(a.s, b.s)
      if not a.osc.isNil and not b.osc.isNil:
        addErr(s)
      else:
        terms.add STerm(c: cMul(a.c, b.c), s: s, osc: (if a.osc.isNil: b.osc else: a.osc))
  if x.hasErr: addErr(scMul(x.err, lead(y)))
  if y.hasErr: addErr(scMul(y.err, lead(x)))
  settle(terms, hasErr, err, ctx)

proc withErr*(x: Ser; e: Sc): Ser =
  var r = x
  r.err = maxSc(x.err, x.hasErr, e)
  r.hasErr = true
  var kept: seq[STerm]
  for t in r.t:
    if scCmp(t.s, r.err) > 0: kept.add t
  r.t = kept
  r

type
  LeadKind* = enum
    lkZero
    lkPlain
    lkOsc

proc leadOf*(x: Ser): tuple[kind: LeadKind, c: Cst, s: Sc] =
  if x.isExactZero: return (lkZero, cZero(), scOne())
  if x.t.len == 0: needMore()
  let s = x.t[0].s
  var c = cZero()
  var osc = false
  for t in x.t:
    if t.s.key != s.key: break
    if t.osc.isNil: c = t.c
    else: osc = true
  if osc: return (lkOsc, c, s)
  (lkPlain, c, s)

proc eventualSign*(x: Ser): int =
  let (k, c, _) = leadOf(x)
  case k
  of lkZero: 0
  of lkPlain: cSign(c)
  of lkOsc: undecided("a value that keeps changing sign near the point is compared")

proc split*(x: Ser): tuple[inf: Ser, c: Cst, small: Ser, oscAtOne: bool] =
  var inf, small: Ser
  var c = cZero()
  var osc = false
  for t in x.t:
    let k = scCmp(t.s, scOne())
    if k > 0: inf.t.add t
    elif k == 0:
      if t.osc.isNil: c = t.c else: osc = true
    else: small.t.add t
  if x.hasErr:
    if not toZero(x.err): needMore()
    small.hasErr = true
    small.err = x.err
  (inf, c, small, osc)

proc compose*(u: Ser; coef: proc (k: int): Cst; ctx: SCtx): Ser =
  result = sConst(coef(0))
  if u.isExactZero: return
  let lu = lead(u)
  var pw = sConst(cOne())
  for k in 1 .. ctx.n + 1:
    pw = mul(pw, u, ctx)
    if pw.isExactZero: return
    if result.hasErr and scCmp(lead(pw), result.err) <= 0: return
    let c = coef(k)
    if not c.isZero: result = add(result, scaleC(pw, c), ctx)
  var e = lu
  for _ in 1 .. ctx.n + 1: e = scMul(e, lu)
  result = withErr(result, e)

proc ratC(a, b: int64): Cst = cRat(rat(toBig(a), toBig(b)))

proc factC(k: int): Rat =
  var f = toBig(1)
  for i in 2 .. k: f = f * toBig(int64(i))
  rat(toBig(1), f)

proc expCoef(k: int): Cst = cRat(factC(k))
proc lnCoef(k: int): Cst =
  if k == 0: cZero() else: ratC((if (k and 1) == 1: 1 else: -1), int64(k))
proc sinCoef(k: int): Cst =
  if (k and 1) == 0: cZero() else: cScale(cRat(factC(k)), ri((if (k mod 4) == 1: 1 else: -1)))
proc cosCoef(k: int): Cst =
  if (k and 1) == 1: cZero() else: cScale(cRat(factC(k)), ri((if (k mod 4) == 0: 1 else: -1)))
proc atanCoef(k: int): Cst =
  if (k and 1) == 0: cZero() else: ratC((if (k mod 4) == 1: 1 else: -1), int64(k))
proc geomCoef(k: int): Cst =
  cInt(if (k and 1) == 0: 1 else: -1)

proc binomCoef(r: Cst): proc (k: int): Cst =
  result = proc (k: int): Cst =
    var c = cOne()
    for i in 0 ..< k:
      c = cMul(c, cScale(cSub(r, cInt(i)), rat(toBig(1), toBig(int64(i + 1)))))
    c

proc relative(x: Ser; c0: Cst; s0: Sc; ctx: SCtx): Ser =
  let ic = cInv(c0)
  let is0 = scInv(s0)
  var terms: seq[STerm]
  var first = true
  for t in x.t:
    if first and t.s.key == s0.key and t.osc.isNil:
      first = false
      continue
    terms.add STerm(c: cMul(t.c, ic), s: scMul(t.s, is0), osc: t.osc)
  settle(terms, x.hasErr, (if x.hasErr: scMul(x.err, is0) else: scOne()), ctx)

proc invS*(x: Ser; ctx: SCtx): Ser =
  let (k, c0, s0) = leadOf(x)
  case k
  of lkZero: domain("a division by 0")
  of lkOsc: undecided("a division by a value that keeps changing near the point")
  of lkPlain: discard
  let u = relative(x, c0, s0, ctx)
  scaleS(scaleC(compose(u, geomCoef, ctx), cInv(c0)), scInv(s0))

proc divS*(x, y: Ser; ctx: SCtx): Ser = mul(x, invS(y, ctx), ctx)

proc powS*(x: Ser; r: Cst; ctx: SCtx): Ser =
  if r.isZero: return sConst(cOne())
  if r.isRat and r.ratOf.isInt:
    let k = r.ratOf
    if cmpR(k, ri(0)) > 0 and cmpR(k, ri(64)) <= 0:
      let kk = ratInt(k)
      result = sConst(cOne())
      var base = x
      var e = kk
      while e > 0:
        if (e and 1) == 1: result = mul(result, base, ctx)
        e = e shr 1
        if e > 0: base = mul(base, base, ctx)
      return
    if cmpR(k, ri(0)) < 0 and cmpR(k, ri(-64)) >= 0:
      return invS(powS(x, cNeg(r), ctx), ctx)
  let (kind, c0, s0) = leadOf(x)
  case kind
  of lkZero:
    if cSign(r) > 0: return sZero()
    domain(zeroPower & ", a division by 0")
  of lkOsc: undecided("a power of a value that keeps changing near the point")
  of lkPlain: discard
  let whole = r.isRat and r.ratOf.isInt
  var cr: Cst
  if cSign(c0) < 0:
    if not whole: domain(brokenPower)
    cr = cPowRat(c0, r.ratOf)
  else:
    cr = if r.isRat: cPowRat(c0, r.ratOf) else: cExp(cMul(r, cLn(c0)))
  let u = relative(x, c0, s0, ctx)
  scaleS(scaleC(compose(u, binomCoef(r), ctx), cr), scPow(s0, r))

proc rootS*(x: Ser; n: int; ctx: SCtx): Ser =
  let r = cRat(rat(toBig(1), toBig(int64(n))))
  if (n and 1) == 1:
    let (kind, c0, _) = leadOf(x)
    if kind == lkPlain and cSign(c0) < 0: return neg(powS(neg(x), r, ctx))
  let (kind, c0, _) = leadOf(x)
  if kind == lkPlain and cSign(c0) < 0: domain(evenRoot)
  powS(x, r, ctx)

proc expS*(x: Ser; ctx: SCtx): Ser =
  let (inf, c, small, oscAtOne) = split(x)
  if oscAtOne: undecided("e to a power that keeps changing near the point")
  var a = cZero()
  var b: seq[Cst]
  var phi: seq[PT]
  for t in inf.t:
    if not t.osc.isNil: undecided("e to a power that keeps changing near the point")
    if t.s.phi.len > 0: notRead("e to the power of an exponential")
    let s = t.s
    if s.a.isZero and s.b.len >= 1 and s.b[^1].isOne:
      var unit = true
      for i in 0 ..< s.b.len - 1:
        if not s.b[i].isZero: unit = false
      if unit:
        let k = s.b.len
        if k == 1: a = cSub(a, t.c)
        else:
          while b.len < k - 1: b.add cZero()
          b[k - 2] = cAdd(b[k - 2], t.c)
        continue
    if scCmp(s, scL(1)) > 0:
      phi.add PT(c: t.c, s: s)
    else:
      notRead("e to a power that grows more slowly than the logarithm, other than a multiple of it")
  phi.sort(proc (u, v: PT): int = -cmpPlain(u.s, v.s))
  let scale = mkSc(a, b, phi)
  let rest = compose(small, expCoef, ctx)
  scaleS(scaleC(rest, cExp(c)), scale)

proc lnScale(s: Sc; ctx: SCtx): Ser =
  var terms: seq[STerm]
  if not s.a.isZero: terms.add STerm(c: cNeg(s.a), s: scL(1))
  for i, bk in s.b:
    if not bk.isZero: terms.add STerm(c: bk, s: scL(i + 2))
  for p in s.phi: terms.add STerm(c: p.c, s: p.s)
  settle(terms, false, scOne(), ctx)

proc lnS*(x: Ser; ctx: SCtx): Ser =
  let (kind, c0, s0) = leadOf(x)
  case kind
  of lkZero: domain("the logarithm of 0")
  of lkOsc: undecided("the logarithm of a value that keeps changing near the point")
  of lkPlain: discard
  if cSign(c0) < 0: domain("the logarithm of a number below 0")
  let u = relative(x, c0, s0, ctx)
  add(add(sConst(cLn(c0)), lnScale(s0, ctx), ctx), compose(u, lnCoef, ctx), ctx)

proc oscOf(x: Ser; isSin: bool): Osc =
  var parts: seq[string]
  for t in x.t: parts.add t.c.key & "*" & t.s.key & (if t.osc.isNil: "" else: "*" & t.osc.key)
  Osc(key: (if isSin: "sin(" else: "cos(") & parts.join(" + ") & ")",
      arg: Ser(t: x.t))

proc trigS(x: Ser; isSin: bool; ctx: SCtx): Ser =
  var (inf, c, small, oscAtOne) = split(x)
  if ctx.seqDir != 0 and not oscAtOne:
    let lin = scT(cInt(-1)).key
    var kept: seq[STerm]
    for t in inf.t:
      if t.s.key == lin and t.osc.isNil:
        let a = if ctx.seqDir > 0: t.c else: cNeg(t.c)
        let r = cDiv(a, cPi())
        if r.isRat:
          let q = r.ratOf
          if bitLen(q.num) > 40 or bitLen(q.den) > 40:
            undecided("a sine or cosine with a period of more than 10^12 whole numbers")
          let pn = abs(q.num.toInt64)
          let qd = q.den.toInt64
          var (g, h) = (pn, 2 * qd)
          while h != 0: (g, h) = (h, g mod h)
          let d = 2 * qd div g
          if ctx.seqP mod d != 0:
            var e = newException(NeedPeriod, "a period is needed")
            e.period = d
            raise e
          c = cAdd(c, cMul(a, cInt(ctx.seqJ)))
          continue
      kept.add t
    if kept.len != inf.t.len:
      inf.t = kept
      var y = Ser(t: inf.t, hasErr: x.hasErr, err: x.err)
      if not c.isZero: y.t.add STerm(c: c, s: scOne())
      for t in small.t: y.t.add t
      return trigS(settle(y.t, y.hasErr, y.err, ctx), isSin, SCtx(n: ctx.n))
  if inf.t.len > 0:
    var exact = x
    exact.hasErr = false
    result = Ser(t: @[STerm(c: cOne(), s: scOne(), osc: oscOf(exact, isSin))])
    if x.hasErr: result = withErr(result, x.err)
    return
  if oscAtOne: undecided("the sine or cosine of a value that keeps changing near the point")
  let cs = compose(small, cosCoef, ctx)
  let sn = compose(small, sinCoef, ctx)
  if isSin: add(scaleC(cs, cSin(c)), scaleC(sn, cCos(c)), ctx)
  else: sub(scaleC(cs, cCos(c)), scaleC(sn, cSin(c)), ctx)

proc sinS*(x: Ser; ctx: SCtx): Ser =
  if x.hasErr and not toZero(x.err): return Ser(hasErr: true, err: scOne())
  trigS(x, true, ctx)

proc cosS*(x: Ser; ctx: SCtx): Ser =
  if x.hasErr and not toZero(x.err): return Ser(hasErr: true, err: scOne())
  trigS(x, false, ctx)

proc atanS*(x: Ser; ctx: SCtx): Ser =
  let (kind, c0, s0) = leadOf(x)
  case kind
  of lkZero: return sZero()
  of lkOsc: undecided("the arctangent of a value that keeps changing near the point")
  of lkPlain: discard
  let k = scCmp(s0, scOne())
  if k < 0: return compose(x, atanCoef, ctx)
  if k > 0:
    let half = cScale(cPi(), rat(toBig(1), toBig(2)))
    let a = compose(invS(x, ctx), atanCoef, ctx)
    return sub(sConst(if cSign(c0) > 0: half else: cNeg(half)), a, ctx)
  let (_, c, small, _) = split(x)
  let den = add(sConst(cAdd(cOne(), cMul(c, c))), scaleC(small, c), ctx)
  let w = divS(small, den, ctx)
  add(sConst(cAtan(c)), compose(w, atanCoef, ctx), ctx)

proc absS*(x: Ser): Ser =
  let (kind, c0, s0) = leadOf(x)
  case kind
  of lkZero: sZero()
  of lkOsc: Ser(hasErr: true, err: s0)
  of lkPlain: (if cSign(c0) < 0: neg(x) else: x)

proc limitOf*(x: Ser): tuple[kind: int, c: Cst] =
  let (k, c0, s0) = leadOf(x)
  case k
  of lkZero: (0, cZero())
  of lkOsc: undecided("a value that keeps changing near the point is rounded or compared")
  of lkPlain:
    let r = scCmp(s0, scOne())
    if r < 0: (0, cZero())
    elif r == 0: (0, c0)
    else: ((if cSign(c0) > 0: 1 else: -1), cZero())

proc floorS*(x: Ser; ctx: SCtx; mode: int): Ser =
  let (k, c) = limitOf(x)
  if k != 0:
    return withErr(x, scOne())
  var target = c
  if mode == 2: target = cAdd(c, cRat(rat(toBig(1), toBig(2))))
  let n = cFloor(target)
  let atInt = cSub(target, cRat(rb(n))).isZero
  if not atInt:
    let v = if mode == 1: n + toBig(1) else: n
    return sConst(cRat(rb(v)))
  let s = eventualSign(sub(x, sConst(c), ctx))
  let v = case mode
    of 0: (if s < 0: n - toBig(1) else: n)
    of 1: (if s > 0: n + toBig(1) else: n)
    else:
      if s > 0: n
      elif s < 0: n - toBig(1)
      else: (if cSign(c) > 0: n else: n - toBig(1))
  sConst(cRat(rb(v)))

var bernoulliCache {.threadvar.}: seq[Rat]

proc bernoulli(m: int): Rat =
  while bernoulliCache.len <= m:
    let k = bernoulliCache.len
    if k == 0:
      bernoulliCache.add ri(1)
      continue
    var s = ri(0)
    var c = toBig(1)
    for i in 0 ..< k:
      s = s + rat(c, toBig(1)) * bernoulliCache[i]
      c = divmod(c * toBig(int64(k + 1 - i)), toBig(int64(i + 1))).q
    bernoulliCache.add(rat(toBig(-1), toBig(int64(k + 1))) * s)
  bernoulliCache[m]

proc lnFactS*(x: Ser; ctx: SCtx): Ser =
  let lx = lnS(x, ctx)
  let half = cRat(rat(toBig(1), toBig(2)))
  var r = mul(add(x, sConst(half), ctx), lx, ctx)
  r = sub(r, x, ctx)
  r = add(r, sConst(cScale(cLn(cMul(cInt(2), cPi())), rat(toBig(1), toBig(2)))), ctx)
  let y = invS(x, ctx)
  let y2 = mul(y, y, ctx)
  var pw = y
  let kk = max(1, min(ctx.n, 40))
  for k in 1 .. kk:
    let b = bernoulli(2 * k)
    r = add(r, scaleC(pw, cRat(b * rat(toBig(1), toBig(int64(2 * k * (2 * k - 1)))))), ctx)
    pw = mul(pw, y2, ctx)
  withErr(r, scPow(lead(x), cInt(-(2 * kk + 1))))
