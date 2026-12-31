const distNames* = ["\\mathcal{N}", "\\mathcal{U}", "\\mathcal{E}", "\\mathcal{B}", "\\mathcal{P}",
                    "\\mathcal{G}"]
const gammaScale = "\\mathcal{G}_{\\texttt{scale}}"
const gammaRate = "\\mathcal{G}_{\\texttt{rate}}"
const gammaHow = "the gamma distribution's parameters are named in its subscript: " &
  "\\mathcal{G}_{\\texttt{scale}}(k, \\theta), a shape and a scale, or " &
  "\\mathcal{G}_{\\texttt{rate}}(\\alpha, \\beta), a shape and a rate."
const sampleNames* = ["\\operatorname{sample}"]

proc dyOf(v: Value): Dy =
  let x = numOf(v)
  if x.kind == vkInt: Dy(m: bigOf(x), e: 0) else: dyF(x.f)

proc distParam(name: string; args: seq[Value]; k: int; what: string): Value =
  let v = args[k]
  if v.kind notin {vkInt, vkFloat} or not finiteNum(v):
    fail(name & "'s " & what & " must be a finite number; it was given " & kindText(v) & ".")
  v

proc gammaName(base: Value): string =
  if base.isNil: fail("\\mathcal{G} on its own: " & gammaHow)
  let t = if base.kind == vkStr: base.s else: ""
  case t
  of "scale": gammaScale
  of "rate": gammaRate
  else: fail("\\mathcal{G}_{" & (if base.kind == vkStr: "\\texttt{" & t & "}" else: $base) &
             "}: " & gammaHow)

proc newDist(name: string; args: seq[Value]): Value =
  let zero = newInt(0)
  case name
  of "\\mathcal{N}":
    let mu = distParam(name, args, 0, "mean")
    let s2 = distParam(name, args, 1, "variance")
    if cmpNum(s2, zero) <= 0: fail(name & "'s variance must be above 0; it was given " & $s2 & ".")
    Value(kind: vkDist, dname: name, dparams: @[mu, s2])
  of "\\mathcal{U}":
    let a = distParam(name, args, 0, "lower end")
    let b = distParam(name, args, 1, "upper end")
    if cmpNum(a, b) >= 0:
      fail(name & "(a, b) needs a < b; it was given " & $a & " and " & $b & ".")
    Value(kind: vkDist, dname: name, dparams: @[a, b])
  of "\\mathcal{E}", "\\mathcal{P}":
    let lam = distParam(name, args, 0, "rate")
    if cmpNum(lam, zero) <= 0: fail(name & "'s rate must be above 0; it was given " & $lam & ".")
    Value(kind: vkDist, dname: name, dparams: @[lam])
  of "\\mathcal{B}":
    let p = distParam(name, args, 0, "probability")
    if cmpNum(p, zero) < 0 or cmpNum(p, newInt(1)) > 0:
      fail(name & "'s probability must be from 0 to 1; it was given " & $p & ".")
    Value(kind: vkDist, dname: name, dparams: @[p])
  of gammaScale, gammaRate:
    let isRate = name == gammaRate
    let k = distParam(name, args, 0, "shape")
    let s = distParam(name, args, 1, (if isRate: "rate" else: "scale"))
    if cmpNum(k, zero) <= 0: fail(name & "'s shape must be above 0; it was given " & $k & ".")
    if cmpNum(s, zero) <= 0:
      fail(name & "'s " & (if isRate: "rate" else: "scale") & " must be above 0; it was given " &
           $s & ".")
    Value(kind: vkDist, dname: name, dparams: @[k, s])
  else:
    fail("\\mathcal{G} on its own: " & gammaHow)

proc drawFrom(d: Value): Value =
  case d.dname
  of "\\mathcal{N}":
    let g = progRng.nextGaussian()
    newFloat(fOf(d.dparams[0]) + fsqrt(fOf(d.dparams[1])) * g)
  of "\\mathcal{U}":
    let a = fOf(d.dparams[0])
    let b = fOf(d.dparams[1])
    newFloat(a + (b - a) * progRng.nextFloat())
  of "\\mathcal{E}":
    newFloat(-fln(1.0 - progRng.nextFloat()) / fOf(d.dparams[0]))
  of "\\mathcal{B}":
    newInt(if cmpNum(newFloat(progRng.nextFloat()), d.dparams[0]) < 0: 1 else: 0)
  of gammaScale, gammaRate:
    proc unit(k: float64): float64 =
      let d = k - 1.0 / 3.0
      let c = 1.0 / fsqrt(9.0 * d)
      while true:
        let x = progRng.nextGaussian()
        var v = 1.0 + c * x
        if v <= 0.0: continue
        v = v * v * v
        let u = 1.0 - progRng.nextFloat()
        if u < 1.0 - 0.0331 * (x * x) * (x * x): return d * v
        if fln(u) < 0.5 * x * x + d * (1.0 - v + fln(v)): return d * v
    let k = fOf(d.dparams[0])
    let s = fOf(d.dparams[1])
    var g: float64
    if k >= 1.0:
      g = unit(k)
    else:
      g = unit(k + 1.0)
      let u = 1.0 - progRng.nextFloat()
      g = g * fpow(u, 1.0 / k)
    newFloat(if d.dname == gammaRate: g / s else: g * s)
  else:
    let lam = fOf(d.dparams[0])
    if lam > 1e7: cannotWorkOut("sampling \\mathcal{P}(\\lambda) for \\lambda above 10^7")
    var k = 0'i64
    var t = 0.0
    while true:
      t += -fln(1.0 - progRng.nextFloat())
      if t > lam: break
      inc k
    newInt(k)

proc sampleOf(name: string; args: seq[Value]): Value =
  var n = -1'i64
  if args.len == 2:
    let c = args[1]
    if c.kind != vkInt or c.isBig or c.i < 0:
      fail(name & "'s count is an int, 0 or more; it was given " & kindText(c) & ".")
    n = c.i
  let src = args[0]
  var pick: proc (): Value
  if src.kind == vkDist:
    pick = proc (): Value = drawFrom(src)
  elif src.isTemplate:
    fail(name & " draws from a distribution or a list, not a template.")
  elif src.isList or src.single:
    let xs = if src.isList: src.items else: @[unflag(src)]
    if xs.len == 0: fail(name & " draws from an empty list: there is nothing to draw.")
    pick = proc (): Value = xs[int(progRng.next() mod uint64(xs.len))]
  else:
    fail(name & " draws from a distribution or a list; it was given " & kindText(src) & ".")
  if n < 0: return pick()
  var res = newSeqOfCap[Value](n)
  for _ in 1 .. n: res.add pick()
  newList(res)

proc distMean(d: Value): Value =
  let p = d.dparams
  case d.dname
  of "\\mathcal{N}": newFloat(fOf(p[0]))
  of "\\mathcal{U}": qFloat((qOf(p[0]) + qOf(p[1])) / qi(toBig(2)))
  of "\\mathcal{E}": qFloat(qone() / qOf(p[0]))
  of gammaScale: qFloat(qOf(p[0]) * qOf(p[1]))
  of gammaRate: qFloat(qOf(p[0]) / qOf(p[1]))
  else: newFloat(fOf(p[0]))

proc distVariance(d: Value): Value =
  let p = d.dparams
  case d.dname
  of "\\mathcal{N}": newFloat(fOf(p[1]))
  of "\\mathcal{U}":
    let w = qOf(p[1]) - qOf(p[0])
    qFloat(w * w / qi(toBig(12)))
  of "\\mathcal{E}":
    let l = qOf(p[0])
    qFloat(qone() / (l * l))
  of "\\mathcal{B}":
    let q = qOf(p[0])
    qFloat(q * (qone() - q))
  of gammaScale: qFloat(qOf(p[0]) * qOf(p[1]) * qOf(p[1]))
  of gammaRate: qFloat(qOf(p[0]) / (qOf(p[1]) * qOf(p[1])))
  else: newFloat(fOf(p[0]))

proc densityOf(name: string; args: seq[Value]; cumulative: bool): Value =
  if args[1].kind != vkDist:
    fail(name & " takes a number and a distribution, " & name & "(x, D); its second argument is " & kindText(args[1]) & ".")
  let xv = args[0]
  if xv.kind notin {vkInt, vkFloat}:
    fail(name & "'s x is a number; it was given " & kindText(xv) & ".")
  let d = args[1]
  let p = d.dparams
  let x = fOf(xv)
  if x != x: undefinedResult(name & " at nan")
  if abs(x) == Inf:
    return newFloat(if cumulative and x > 0: 1.0 else: 0.0)
  let zero = newInt(0)
  case d.dname
  of "\\mathcal{N}":
    let r = if cumulative: crNormCdf(dyOf(xv), dyOf(p[0]), dyOf(p[1]))
            else: crNormPdf(dyOf(xv), dyOf(p[0]), dyOf(p[1]))
    newFloat(r)
  of "\\mathcal{U}":
    let below = cmpNum(xv, p[0]) < 0
    let above = cmpNum(xv, p[1]) > 0
    if cumulative:
      if below: return newFloat(0.0)
      if above: return newFloat(1.0)
      return qFloat((qOf(xv) - qOf(p[0])) / (qOf(p[1]) - qOf(p[0])))
    if below or above: return newFloat(0.0)
    qFloat(qone() / (qOf(p[1]) - qOf(p[0])))
  of "\\mathcal{E}":
    if cmpNum(xv, zero) < 0: return newFloat(0.0)
    newFloat(if cumulative: crExpCdf(dyOf(xv), dyOf(p[0])) else: crExpPdf(dyOf(xv), dyOf(p[0])))
  of gammaScale, gammaRate:
    let c = cmpNum(xv, zero)
    if c < 0: return newFloat(0.0)
    let rate = d.dname == gammaRate
    if c == 0:
      if cumulative: return newFloat(0.0)
      let kc = cmpNum(p[0], newInt(1))
      if kc < 0: return newFloat(Inf)
      if kc > 0: return newFloat(0.0)
      return (if rate: qFloat(qOf(p[1])) else: qFloat(qone() / qOf(p[1])))
    try:
      newFloat(if cumulative: crGammaCdf(dyOf(xv), dyOf(p[0]), dyOf(p[1]), rate)
               else: crGammaPdf(dyOf(xv), dyOf(p[0]), dyOf(p[1]), rate))
    except CRUndecided as e:
      cannotWorkOut(e.msg)
  of "\\mathcal{B}":
    if not cumulative:
      fail(name & ": " & $d & " is discrete: it has no density.")
    if cmpNum(xv, zero) < 0: return newFloat(0.0)
    if cmpNum(xv, newInt(1)) < 0: return qFloat(qone() - qOf(p[0]))
    newFloat(1.0)
  else:
    if not cumulative:
      fail(name & ": " & $d & " is discrete: it has no density.")
    if cmpNum(xv, zero) < 0: return newFloat(0.0)
    var k: int64
    if xv.kind == vkInt:
      if xv.isBig: return newFloat(1.0)
      k = xv.i
    else:
      let f = floor(xv.f)
      if f >= 9.0e18: return newFloat(1.0)
      k = int64(f)
    try:
      newFloat(crPoissonCdf(k, dyOf(p[0])))
    except CRUndecided as e:
      cannotWorkOut(e.msg)

proc describedDist(rt: Runtime; v: Value): Value =
  if v.isNil or v.kind != vkToken: return v
  let tr = rt.traits.lookupTraits(v.tok)
  if tr.isNone: return v
  var found: seq[Value]
  for t in tr.get:
    if t.kind == trDist and not found.anyIt($it == $t.dist): found.add t.dist
  if found.len == 0: return v
  if found.len > 1:
    fail(v.tok & " is described by " & $found.len & " distributions (NAME \\sim ..), and a token follows one.")
  found[0]

proc distBuiltin(rt: Runtime; name: string; args: seq[Value]; base: Value; handled: var bool): Value =
  handled = true
  if name in distNames:
    if name == "\\mathcal{G}": return newDist(gammaName(base), args)
    if base != nil: fail(name & " takes no subscript.")
    return newDist(name, args)
  var args = args
  if name in ["\\operatorname{sample}", "\\operatorname{pdf}", "\\operatorname{cdf}", "\\mathds{E}", "\\operatorname{Var}", "\\operatorname{variance}"]:
    let k = if name in ["\\operatorname{pdf}", "\\operatorname{cdf}"]: 1 else: 0
    if k < args.len: args[k] = rt.describedDist(args[k])
  case name
  of "\\operatorname{sample}":
    sampleOf(name, args)
  of "\\operatorname{pdf}":
    densityOf(name, args, false)
  of "\\operatorname{cdf}":
    densityOf(name, args, true)
  of "\\mathds{E}":
    if args[0].kind == vkDist:
      return distMean(args[0])
    handled = false
    nil
  of "\\operatorname{Var}", "\\operatorname{variance}":
    if args[0].kind == vkDist:
      return distVariance(args[0])
    handled = false
    nil
  else:
    handled = false
    nil
