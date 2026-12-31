import std/[algorithm, tables, strutils]
import bignum, intervals

const
  zeroPower* = "0 to a power below 0"
  brokenPower* = "a number below 0 to a power that is not whole"
  evenRoot* = "an even root of a number below 0"
  lowLog* = "the logarithm of a number not above 0"
  farArc* = "\\arcsin or \\arccos of a number beyond -1 or 1"
  changingFactorial* = "a factorial or a binomial coefficient of a value that changes, in an integral"

type
  LimitUndecided* = object of CatchableError

  Rat* = object
    num*, den*: BigInt

  AtomKind* = enum
    akPi
    akE
    akRoot
    akLnInt
    akExp
    akLn
    akSin
    akCos
    akAtan
    akBase

  Atom* = ref object
    key*: string
    kind*: AtomKind
    n*: BigInt
    arg*: Cst
    ivp: int
    ivv: Iv

  Fac* = object
    a*: Atom
    ex*: Rat

  Term* = object
    c*: Rat
    f*: seq[Fac]
    key*: string

  Poly* = seq[Term]

  DFac* = object
    s*: Poly
    k*: int
    key*: string

  Cst* = ref object
    p*: Poly
    d*: seq[DFac]
    keyText: string
    keyDone: bool
    ivp: int
    ivv: Iv

proc undecided*(msg: string) {.noreturn.} =
  raise newException(LimitUndecided, msg)

const maxBits = 1 shl 18

var workDone* {.threadvar.}: int
var workBudget* {.threadvar.}: int
var exactDepth* {.threadvar.}: int

proc spend*(n = 1) =
  workDone += n
  if workBudget > 0 and workDone > workBudget:
    undecided("working it out takes more steps than are allowed")

func bgcd(a, b: BigInt): BigInt =
  var x = abs(a)
  var y = abs(b)
  while not y.isZero:
    let r = divmod(x, y).r
    x = y
    y = r
  x

proc guard(b: BigInt) =
  if bitLen(b) > maxBits: undecided("its constants grow too large")

proc rat*(n, d: BigInt): Rat =
  if d.isZero: raise newException(DivByZeroDefect, "rat: zero denominator")
  if n.isZero: return Rat(num: toBig(0), den: toBig(1))
  var nn = n
  var dd = d
  if dd.isNeg:
    nn = -nn
    dd = -dd
  let g = bgcd(nn, dd)
  if not (g == toBig(1)):
    nn = divmod(nn, g).q
    dd = divmod(dd, g).q
  guard(nn)
  guard(dd)
  Rat(num: nn, den: dd)

func ri*(i: int64): Rat = Rat(num: toBig(i), den: toBig(1))
func rb*(b: BigInt): Rat = Rat(num: b, den: toBig(1))
func isZero*(r: Rat): bool = r.num.isZero
func isInt*(r: Rat): bool = r.den == toBig(1)
func sgn*(r: Rat): int = r.num.sign
proc `+`*(a, b: Rat): Rat = rat(a.num * b.den + b.num * a.den, a.den * b.den)
proc `-`*(a: Rat): Rat = Rat(num: -a.num, den: a.den)
proc `-`*(a, b: Rat): Rat = a + (-b)
proc `*`*(a, b: Rat): Rat = rat(a.num * b.num, a.den * b.den)
proc inv*(a: Rat): Rat = rat(a.den, a.num)
proc `/`*(a, b: Rat): Rat = a * inv(b)
func cmpR*(a, b: Rat): int = cmp(a.num * b.den, b.num * a.den)
func `==`*(a, b: Rat): bool = a.num == b.num and a.den == b.den
func floorR*(a: Rat): BigInt = floorDivMod(a.num, a.den).q
func `$`*(a: Rat): string = (if a.isInt: $a.num else: $a.num & "/" & $a.den)

proc powR*(a: Rat; k: int): Rat =
  if k >= 0: rat(pow(a.num, k), pow(a.den, k))
  else: rat(pow(a.den, -k), pow(a.num, -k))

proc ratInt*(r: Rat): int =
  if not r.isInt or not r.num.fitsInt64 or abs(r.num.toInt64) > (1 shl 30):
    undecided("a power too large to work with")
  int(r.num.toInt64)

proc ratIv*(r: Rat; p: int): Iv =
  if r.isInt: return iv(dyB(r.num))
  Iv(lo: divRound(dyB(r.num), dyB(r.den), p, false), hi: divRound(dyB(r.num), dyB(r.den), p, true))

var smallPrimes {.threadvar.}: seq[int]

proc primes(): seq[int] =
  if smallPrimes.len == 0:
    const lim = 1 shl 16
    var sieve = newSeq[bool](lim + 1)
    for i in 2 .. lim:
      if not sieve[i]:
        smallPrimes.add i
        var j = i * i
        while j <= lim:
          sieve[j] = true
          j += i
  smallPrimes

func icbrt(n: BigInt): BigInt =
  if n.isZero: return n
  var x = toBig(1) shl ((bitLen(n) + 2) div 3 + 1)
  while true:
    let y = divmod(x * toBig(2) + divmod(n, x * x).q, toBig(3)).q
    if cmp(y, x) >= 0: break
    x = y
  while cmp(x * x * x, n) > 0: x = x - toBig(1)
  while cmp((x + toBig(1)) * (x + toBig(1)) * (x + toBig(1)), n) <= 0: x = x + toBig(1)
  x

proc factorInt*(n0: BigInt): seq[tuple[p: BigInt, k: int]] =
  var n = abs(n0)
  for p in primes():
    let bp = toBig(p)
    if cmp(bp * bp, n) > 0: break
    var k = 0
    while true:
      let (q, r) = divmod(n, bp)
      if not r.isZero: break
      n = q
      inc k
    if k > 0: result.add (bp, k)
  if cmp(n, toBig(1)) > 0:
    var m = 1
    var b = n
    while true:
      let s = isqrt(b)
      if s * s == b and cmp(s, toBig(1)) > 0:
        b = s
        m *= 2
        continue
      let c = icbrt(b)
      if c * c * c == b and cmp(c, toBig(1)) > 0:
        b = c
        m *= 3
        continue
      break
    result.add (b, m)
  result.sort(proc (x, y: tuple[p: BigInt, k: int]): int = cmp(x.p, y.p))

var atomTab {.threadvar.}: Table[string, Atom]

proc beginExact*() =
  if exactDepth == 0: atomTab = initTable[string, Atom]()
  inc exactDepth

proc endExact*() =
  dec exactDepth

proc facKey(f: Fac): string = f.a.key & "^" & $f.ex

proc monoKey(fs: seq[Fac]): string =
  var parts: seq[string]
  for f in fs: parts.add facKey(f)
  parts.join("*")

proc polyKey(p: Poly): string =
  var parts: seq[string]
  for t in p: parts.add $t.c & (if t.key.len > 0: "*" & t.key else: "")
  if parts.len == 0: "0" else: parts.join(" + ")

proc key*(c: Cst): string =
  if not c.keyDone:
    var s = polyKey(c.p)
    for f in c.d: s.add " / (" & f.key & ")^" & $f.k
    c.keyText = s
    c.keyDone = true
  c.keyText

proc mkCst(p: Poly; d: seq[DFac] = @[]): Cst =
  result = Cst(p: p, d: d)
  if p.len == 0: result.d = @[]

proc atom(kind: AtomKind; key: string; n = toBig(0); arg: Cst = nil): Atom =
  if key in atomTab: return atomTab[key]
  result = Atom(key: key, kind: kind, n: n, arg: arg)
  atomTab[key] = result

proc piAtom(): Atom = atom(akPi, "pi")
proc eAtom(): Atom = atom(akE, "e")
proc rootAtom(n: BigInt): Atom = atom(akRoot, "r" & $n, n = n)
proc lnIntAtom(n: BigInt): Atom = atom(akLnInt, "L" & $n, n = n)
proc fnAtom(kind: AtomKind; c: Cst): Atom =
  let tag = case kind
            of akExp: "exp"
            of akLn: "ln"
            of akSin: "sin"
            of akCos: "cos"
            of akAtan: "atan"
            else: "base"
  atom(kind, tag & "(" & c.key & ")", arg = c)

proc cRat*(r: Rat): Cst =
  if r.isZero: mkCst(@[]) else: mkCst(@[Term(c: r, f: @[], key: "")])

proc cInt*(i: int64): Cst = cRat(ri(i))
proc cZero*(): Cst = cRat(ri(0))
proc cOne*(): Cst = cRat(ri(1))

func isZero*(c: Cst): bool = c.p.len == 0
func isRat*(c: Cst): bool = c.p.len == 0 or (c.p.len == 1 and c.p[0].f.len == 0 and c.d.len == 0)
func ratOf*(c: Cst): Rat = (if c.p.len == 0: ri(0) else: c.p[0].c)
func isOne*(c: Cst): bool = c.isRat and c.ratOf == ri(1)

proc cMul*(x, y: Cst): Cst
proc cAdd*(x, y: Cst): Cst
proc cNeg*(x: Cst): Cst
proc cInv*(x: Cst): Cst
proc cExp*(x: Cst): Cst

proc polyOf(c: Rat; fs: seq[Fac]): Poly =
  @[Term(c: c, f: fs, key: monoKey(fs))]

proc polyNeg(p: Poly): Poly =
  for t in p: result.add Term(c: -t.c, f: t.f, key: t.key)

proc polyAdd(a, b: Poly): Poly =
  var i = 0
  var j = 0
  while i < a.len or j < b.len:
    if j >= b.len or (i < a.len and a[i].key < b[j].key):
      result.add a[i]
      inc i
    elif i >= a.len or b[j].key < a[i].key:
      result.add b[j]
      inc j
    else:
      let c = a[i].c + b[j].c
      if not c.isZero: result.add Term(c: c, f: a[i].f, key: a[i].key)
      inc i
      inc j

proc mergeFacs(a, b: seq[Fac]): seq[Fac] =
  var i = 0
  var j = 0
  while i < a.len or j < b.len:
    if j >= b.len or (i < a.len and a[i].a.key < b[j].a.key):
      result.add a[i]
      inc i
    elif i >= a.len or b[j].a.key < a[i].a.key:
      result.add b[j]
      inc j
    else:
      let e = a[i].ex + b[j].ex
      if not e.isZero: result.add Fac(a: a[i].a, ex: e)
      inc i
      inc j

proc normalTerm(c0: Rat; fs0: seq[Fac]): Cst =
  spend()
  var c = c0
  var keep: seq[Fac]
  var extra: seq[Cst]
  var exps: seq[Cst]
  for f in fs0:
    case f.a.kind
    of akRoot:
      let k = floorR(f.ex)
      let fr = f.ex - rb(k)
      if not k.isZero:
        if not k.fitsInt64 or abs(k.toInt64) > 100000: undecided("a power too large to work with")
        c = c * powR(rb(f.a.n), int(k.toInt64))
      if not fr.isZero: keep.add Fac(a: f.a, ex: fr)
    of akBase:
      let k = floorR(f.ex)
      let fr = f.ex - rb(k)
      if not k.isZero:
        if not k.fitsInt64 or abs(k.toInt64) > 4096: undecided("a power too large to work with")
        let kk = int(k.toInt64)
        if kk > 0:
          var pw = cOne()
          for _ in 1 .. kk: pw = cMul(pw, f.a.arg)
          extra.add pw
        else:
          var pw = cOne()
          for _ in 1 .. -kk: pw = cMul(pw, f.a.arg)
          extra.add cInv(pw)
      if not fr.isZero: keep.add Fac(a: f.a, ex: fr)
    of akExp:
      exps.add f.a.arg
      if not (f.ex == ri(1)):
        exps[^1] = cMul(cRat(f.ex), f.a.arg)
    of akCos:
      if f.ex.isInt and cmpR(f.ex, ri(2)) >= 0:
        let s = fnAtom(akSin, f.a.arg)
        let oneMinus = cAdd(cOne(), cNeg(normalTerm(ri(1), @[Fac(a: s, ex: ri(2))])))
        let rest = f.ex - ri(2)
        extra.add oneMinus
        if not rest.isZero: extra.add normalTerm(ri(1), @[Fac(a: f.a, ex: rest)])
      else:
        keep.add f
    else:
      keep.add f
  if exps.len == 1 and extra.len == 0:
    keep.add Fac(a: fnAtom(akExp, exps[0]), ex: ri(1))
    keep.sort(proc (x, y: Fac): int = cmp(x.a.key, y.a.key))
    return mkCst(polyOf(c, keep))
  result = mkCst(polyOf(c, keep))
  if exps.len > 0:
    var s = exps[0]
    for k in 1 ..< exps.len: s = cAdd(s, exps[k])
    result = cMul(result, cExp(s))
  for e in extra: result = cMul(result, e)

proc termMul(a, b: Term): Cst =
  if a.f.len == 0 and b.f.len == 0: return cRat(a.c * b.c)
  if a.f.len == 0: return mkCst(@[Term(c: a.c * b.c, f: b.f, key: b.key)])
  if b.f.len == 0: return mkCst(@[Term(c: a.c * b.c, f: a.f, key: a.key)])
  var fs = mergeFacs(a.f, b.f)
  normalTerm(a.c * b.c, fs)

proc termInv(t: Term): Cst =
  var fs: seq[Fac]
  for f in t.f:
    if f.a.kind == akExp:
      fs.add Fac(a: f.a, ex: -f.ex)
    else:
      fs.add Fac(a: f.a, ex: -f.ex)
  normalTerm(inv(t.c), fs)

proc polyMulC(a, b: Poly): Cst =
  var num: Poly
  var rest: seq[Cst]
  for ta in a:
    for tb in b:
      let pr = termMul(ta, tb)
      if pr.d.len == 0: num = polyAdd(num, pr.p)
      else: rest.add pr
  result = mkCst(num)
  for r in rest: result = cAdd(result, r)

proc expandDen(d: seq[DFac]): Cst =
  result = cOne()
  for f in d:
    for _ in 1 .. f.k: result = cMul(result, mkCst(f.s))

proc normalizeDen(p: Poly): tuple[lead: Cst, s: Poly] =
  let li = termInv(p[0])
  var s = cZero()
  for t in p: s = cAdd(s, cMul(mkCst(@[t]), li))
  if s.d.len > 0 or s.p.len == 0 or s.p[0].key != "" or not (s.p[0].c == ri(1)):
    undecided("a quotient that could not be put in order")
  let lead = mkCst(@[p[0]])
  (lead, s.p)

proc mergeDen(a, b: seq[DFac]; sign: int): seq[DFac] =
  var t = initOrderedTable[string, DFac]()
  for f in a: t[f.key] = f
  for f in b:
    if f.key in t:
      var g = t[f.key]
      g.k = if sign == 1: g.k + f.k else: max(g.k, f.k)
      t[f.key] = g
    else:
      t[f.key] = f
  for k, v in t: result.add v
  result.sort(proc (x, y: DFac): int = cmp(x.key, y.key))

proc cancel(c: Cst): Cst =
  if c.d.len == 0 or c.p.len < 2: return c
  let (lead, s) = normalizeDen(c.p)
  let k = polyKey(s)
  for i, f in c.d:
    if f.key == k:
      var d = c.d
      if f.k == 1: d.delete(i)
      else: d[i].k -= 1
      return mkCst(lead.p, d)
  c

proc cMul*(x, y: Cst): Cst =
  if x.isZero or y.isZero: return cZero()
  if x.isRat and y.isRat: return cRat(x.ratOf * y.ratOf)
  if x.isRat and x.ratOf == ri(1): return y
  if y.isRat and y.ratOf == ri(1): return x
  let num = polyMulC(x.p, y.p)
  if x.d.len == 0 and y.d.len == 0 and num.d.len == 0: return num
  cancel(mkCst(num.p, mergeDen(mergeDen(x.d, y.d, 1), num.d, 1)))

proc lift(x: Cst; d: seq[DFac]): Poly =
  var mult: seq[DFac]
  for f in d:
    var have = 0
    for g in x.d:
      if g.key == f.key: have = g.k
    if f.k > have: mult.add DFac(s: f.s, k: f.k - have, key: f.key)
  let m = cMul(mkCst(x.p), expandDen(mult))
  if m.d.len > 0: undecided("a quotient that could not be put in order")
  m.p

proc cAdd*(x, y: Cst): Cst =
  if x.isZero: return y
  if y.isZero: return x
  if x.isRat and y.isRat: return cRat(x.ratOf + y.ratOf)
  if x.d.len == 0 and y.d.len == 0: return mkCst(polyAdd(x.p, y.p))
  let d = mergeDen(x.d, y.d, 0)
  cancel(mkCst(polyAdd(lift(x, d), lift(y, d)), d))

proc cNeg*(x: Cst): Cst = mkCst(polyNeg(x.p), x.d)
proc cSub*(x, y: Cst): Cst = cAdd(x, cNeg(y))

proc cInv*(x: Cst): Cst =
  if x.isZero: raise newException(DivByZeroDefect, "cInv of 0")
  let den = expandDen(x.d)
  if x.p.len == 1: return cMul(den, termInv(x.p[0]))
  let (lead, s) = normalizeDen(x.p)
  var r = mkCst(@[Term(c: ri(1), f: @[], key: "")], @[DFac(s: s, k: 1, key: polyKey(s))])
  r = cMul(r, cInv(lead))
  cMul(r, den)

proc cDiv*(x, y: Cst): Cst = cMul(x, cInv(y))

proc cScale*(x: Cst; r: Rat): Cst = cMul(x, cRat(r))

proc atomIv(a: Atom; p: int): Iv

proc facIv(f: Fac; p: int): Iv =
  let w = p + 16
  if f.ex.isInt:
    let k = ratInt(f.ex)
    if k == 1: return atomIv(f.a, w)
    return ivPowInt(atomIv(f.a, w + 2 * bitLen(f.ex.num)), k, w)
  case f.a.kind
  of akE: ivExp(ratIv(f.ex, w), w)
  else:
    let base = atomIv(f.a, w)
    if not base.isPos: raise newException(IvError, "a power of an atom not seen to be positive")
    ivExp(ivMul(ratIv(f.ex, w), ivLn(base, w), w), w)

proc termIv(t: Term; p: int): Iv =
  let w = p + 8 + 4 * t.f.len
  result = ratIv(t.c, w)
  for f in t.f: result = ivMul(result, facIv(f, w), w)

proc polyIv(q: Poly; p: int): Iv =
  let w = p + 8 + 2 * q.len
  result = ivI(0)
  for t in q: result = ivAdd(result, termIv(t, w), w)

proc evalCst*(c: Cst; p: int): Iv =
  if c.ivp >= p: return c.ivv
  let w = p + 8
  var r = polyIv(c.p, w)
  for f in c.d:
    let s = polyIv(f.s, w + 8)
    r = ivDiv(r, ivPowInt(s, f.k, w), w)
  c.ivp = p
  c.ivv = r
  r

proc atomIv(a: Atom; p: int): Iv =
  if a.ivp >= p: return a.ivv
  let w = p + 8
  let r = case a.kind
    of akPi: piIv(w)
    of akE: ivExp(ivI(1), w)
    of akRoot: iv(dyB(a.n))
    of akLnInt: ivLn(iv(dyB(a.n)), w)
    of akExp: ivExp(evalCst(a.arg, w + 8), w)
    of akLn: ivLn(evalCst(a.arg, w + 8), w)
    of akSin: ivSin(evalCst(a.arg, w + 8), w)
    of akCos: ivCos(evalCst(a.arg, w + 8), w)
    of akAtan: ivAtan(evalCst(a.arg, w + 8), w)
    of akBase: evalCst(a.arg, w)
  a.ivp = p
  a.ivv = r
  r

const signPrecisions = [64, 192, 640, 2048, 6144]

proc cSign*(x: Cst): int =
  if x.isZero: return 0
  if x.isRat: return x.ratOf.sgn
  for p in signPrecisions:
    try:
      let v = evalCst(x, p)
      if v.isPos: return 1
      if v.isNeg: return -1
    except IvError:
      discard
  undecided("whether a constant in it is exactly 0 could not be decided (its first " &
            $(signPrecisions[^1] * 3 div 10) & " digits are 0)")

proc cCmp*(x, y: Cst): int =
  if x.isRat and y.isRat: return cmpR(x.ratOf, y.ratOf)
  cSign(cSub(x, y))

proc cEq*(x, y: Cst): bool = cCmp(x, y) == 0

proc cAtomPow(a: Atom; ex: Rat): Cst = normalTerm(ri(1), @[Fac(a: a, ex: ex)])

proc cPi*(): Cst = cAtomPow(piAtom(), ri(1))
proc cE*(): Cst = cAtomPow(eAtom(), ri(1))

proc ratPow(q: Rat; r: Rat): Cst =
  result = cOne()
  for (p, k) in factorInt(q.num):
    result = cMul(result, cAtomPow(rootAtom(p), ri(k) * r))
  if not (q.den == toBig(1)):
    for (p, k) in factorInt(q.den):
      result = cMul(result, cAtomPow(rootAtom(p), -(ri(k) * r)))

proc positiveAtom(a: Atom): bool =
  a.kind in {akPi, akE, akRoot, akLnInt, akExp, akBase}

proc basePow(q: Poly; r: Rat): Cst =
  if q.len == 1:
    let t = q[0]
    var ok = t.c.sgn > 0
    for f in t.f:
      if not positiveAtom(f.a): ok = false
    if ok:
      var fs: seq[Fac]
      for f in t.f: fs.add Fac(a: f.a, ex: f.ex * r)
      return cMul(ratPow(t.c, r), normalTerm(ri(1), fs))
  if q.len == 1 and q[0].f.len == 0: return ratPow(q[0].c, r)
  let b = fnAtom(akBase, mkCst(q))
  cAtomPow(b, r)

proc cPowRat*(x: Cst; r: Rat): Cst =
  if r.isZero: return cOne()
  if x.isZero: return cZero()
  if r.isInt:
    let k = ratInt(r)
    if abs(k) > 4096: undecided("a power too large to work with")
    var base = x
    var e = abs(k)
    result = cOne()
    while e > 0:
      if (e and 1) == 1: result = cMul(result, base)
      e = e shr 1
      if e > 0: base = cMul(base, base)
    if k < 0: result = cInv(result)
    return
  if x.isRat: return ratPow(x.ratOf, r)
  let sp = cSign(mkCst(x.p))
  result = basePow((if sp < 0: polyNeg(x.p) else: x.p), r)
  for f in x.d:
    let ss = cSign(mkCst(f.s))
    result = cMul(result, basePow((if ss < 0: polyNeg(f.s) else: f.s), -(r * ri(f.k))))

proc cSqrt*(x: Cst): Cst = cPowRat(x, rat(toBig(1), toBig(2)))

proc lnRat(q: Rat): Cst =
  result = cZero()
  for (p, k) in factorInt(q.num):
    result = cAdd(result, cAtomPow(lnIntAtom(p), ri(1)).cScale(ri(k)))
  if not (q.den == toBig(1)):
    for (p, k) in factorInt(q.den):
      result = cSub(result, cAtomPow(lnIntAtom(p), ri(1)).cScale(ri(k)))

proc cExp*(x: Cst): Cst =
  if x.isZero: return cOne()
  if x.d.len > 0: return cAtomPow(fnAtom(akExp, x), ri(1))
  result = cOne()
  var rest: Poly
  for t in x.p:
    if t.f.len == 0:
      result = cMul(result, cAtomPow(eAtom(), t.c))
    elif t.f.len == 1 and t.f[0].ex == ri(1) and t.f[0].a.kind == akLnInt:
      result = cMul(result, cPowRat(cRat(rb(t.f[0].a.n)), t.c))
    elif t.f.len == 1 and t.f[0].ex == ri(1) and t.f[0].a.kind == akLn:
      result = cMul(result, cPowRat(t.f[0].a.arg, t.c))
    else:
      rest.add t
  if rest.len > 0:
    let r = mkCst(rest)
    result = cMul(result, mkCst(polyOf(ri(1), @[Fac(a: fnAtom(akExp, r), ex: ri(1))])))

proc lnAbsPoly(q: Poly): Cst

proc lnAbsAtom(a: Atom): Cst =
  case a.kind
  of akE: cOne()
  of akRoot: lnRat(rb(a.n))
  of akExp: a.arg
  of akBase: lnAbsPoly(a.arg.p)
  else:
    let v = cAtomPow(a, ri(1))
    let s = cSign(v)
    cAtomPow(fnAtom(akLn, (if s < 0: cNeg(v) else: v)), ri(1))

proc lnAbsPoly(q: Poly): Cst =
  if q.len == 1:
    let t = q[0]
    result = lnRat(Rat(num: abs(t.c.num), den: t.c.den))
    for f in t.f: result = cAdd(result, cScale(lnAbsAtom(f.a), f.ex))
    return
  let (lead, s) = normalizeDen(q)
  result = lnAbsPoly(lead.p)
  if lead.d.len > 0: undecided("a logarithm that could not be put in order")
  let sc = mkCst(s)
  let sg = cSign(sc)
  result = cAdd(result, cAtomPow(fnAtom(akLn, (if sg < 0: cNeg(sc) else: sc)), ri(1)))

proc cLn*(x: Cst): Cst =
  if x.isRat: return lnRat(x.ratOf)
  result = lnAbsPoly(x.p)
  for f in x.d: result = cSub(result, cScale(lnAbsPoly(f.s), ri(f.k)))

proc sqrtQ(n: int): Cst = cPowRat(cInt(n), rat(toBig(1), toBig(2)))

proc sinTable(q: Rat): Cst =
  let m = q - rb(floorDivMod(q.num, q.den * toBig(2)).q * toBig(2))
  let half = rat(toBig(1), toBig(2))
  if (m * ri(6)).isInt:
    let k = ratInt(m * ri(6))
    let v = [cZero(), cRat(half), cScale(sqrtQ(3), half), cOne(), cScale(sqrtQ(3), half), cRat(half)]
    return if k < 6: v[k] else: cNeg(v[k - 6])
  if (m * ri(4)).isInt:
    let k = ratInt(m * ri(4))
    let v = [cZero(), cScale(sqrtQ(2), half), cOne(), cScale(sqrtQ(2), half)]
    return if k < 4: v[k] else: cNeg(v[k - 4])
  nil

proc piPart(x: Cst): tuple[q: Rat, rest: Cst] =
  if x.d.len > 0: return (ri(0), x)
  var rest: Poly
  var q = ri(0)
  for t in x.p:
    if t.f.len == 1 and t.f[0].a.kind == akPi and t.f[0].ex == ri(1): q = t.c
    else: rest.add t
  (q, mkCst(rest))

proc negCanonical(x: Cst): bool =
  x.p.len > 0 and x.p[0].c.sgn < 0

proc cCos*(x: Cst): Cst

proc cSin*(x: Cst): Cst =
  if x.isZero: return cZero()
  let (q, rest) = piPart(x)
  if not q.isZero:
    let s0 = sinTable(q)
    if s0 != nil:
      let c0 = sinTable(q + rat(toBig(1), toBig(2)))
      if rest.isZero: return s0
      return cAdd(cMul(s0, cCos(rest)), cMul(c0, cSin(rest)))
  if negCanonical(x): return cNeg(cAtomPow(fnAtom(akSin, cNeg(x)), ri(1)))
  cAtomPow(fnAtom(akSin, x), ri(1))

proc cCos*(x: Cst): Cst =
  if x.isZero: return cOne()
  let (q, rest) = piPart(x)
  if not q.isZero:
    let c0 = sinTable(q + rat(toBig(1), toBig(2)))
    if c0 != nil:
      let s0 = sinTable(q)
      if rest.isZero: return c0
      return cSub(cMul(c0, cCos(rest)), cMul(s0, cSin(rest)))
  if negCanonical(x): return cAtomPow(fnAtom(akCos, cNeg(x)), ri(1))
  cAtomPow(fnAtom(akCos, x), ri(1))

proc cAtan*(x: Cst): Cst =
  if x.isZero: return cZero()
  if negCanonical(x): return cNeg(cAtan(cNeg(x)))
  let third = rat(toBig(1), toBig(3))
  for (v, q) in [(cOne(), rat(toBig(1), toBig(4))), (sqrtQ(3), third),
                 (cScale(sqrtQ(3), third), rat(toBig(1), toBig(6)))]:
    if v.key == x.key: return cScale(cPi(), q)
  cAtomPow(fnAtom(akAtan, x), ri(1))

proc cAsin*(x: Cst): Cst =
  if x.isZero: return cZero()
  if negCanonical(x): return cNeg(cAsin(cNeg(x)))
  let half = rat(toBig(1), toBig(2))
  for (v, q) in [(cOne(), half), (cRat(half), rat(toBig(1), toBig(6))),
                 (cScale(sqrtQ(2), half), rat(toBig(1), toBig(4))),
                 (cScale(sqrtQ(3), half), rat(toBig(1), toBig(3)))]:
    if v.key == x.key: return cScale(cPi(), q)
  cAtan(cDiv(x, cSqrt(cSub(cOne(), cMul(x, x)))))

proc cFloor*(x: Cst): BigInt =
  if x.isRat: return floorR(x.ratOf)
  for p in signPrecisions:
    try:
      let v = evalCst(x, p)
      let lo = floorDivMod(v.lo.m shl max(0, v.lo.e), toBig(1) shl max(0, -v.lo.e)).q
      let hi = floorDivMod(v.hi.m shl max(0, v.hi.e), toBig(1) shl max(0, -v.hi.e)).q
      if lo == hi: return lo
      if hi == lo + toBig(1):
        if cSub(x, cRat(rb(hi))).isZero: return hi
    except IvError:
      discard
  undecided("the whole part of a constant in it could not be decided")

proc cToFloat*(x: Cst): float64 =
  if x.isRat:
    let r = x.ratOf
    return roundQuotient(r.num, r.den, 0)
  var p = 80
  while p <= 8192:
    try:
      let v = evalCst(x, p)
      let a = toFloatScaled(v.lo.m, v.lo.e)
      let b = toFloatScaled(v.hi.m, v.hi.e)
      if a == b: return a
    except IvError:
      discard
    p *= 2
  undecided("the f64 nearest to a constant in it could not be decided")
