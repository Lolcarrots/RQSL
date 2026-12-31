const
  nqRtol = 1e-10
  nqAtol = 1e-12
  gkLimit = 1000
  qEpmach = 2.220446049250313e-16
  qUflow = 2.2250738585072014e-308
  qOflow = 1.7976931348623157e308

const
  xgk21 = [0.995657163025808080735527280689003, 0.973906528517171720077964012084452,
           0.930157491355708226001207180059508, 0.865063366688984510732096688423493,
           0.780817726586416897063717578345042, 0.679409568299024406234327365114874,
           0.562757134668604683339000099272694, 0.433395394129247190799265943165784,
           0.294392862701460198131126603103866, 0.148874338981631210884826001129720,
           0.000000000000000000000000000000000]
  wgk21 = [0.011694638867371874278064396062192, 0.032558162307964727478818972459390,
           0.054755896574351996031381300244580, 0.075039674810919952767043140916190,
           0.093125454583697605535065465083366, 0.109387158802297641899210590325805,
           0.123491976262065851077600525793302, 0.134709217311473325928054001771707,
           0.142775938577060080797094273138717, 0.147739104901338491374841515972068,
           0.149445554002916905664936468389821]
  wg10 = [0.066671344308688137593568809893332, 0.149451349150580593145776339657697,
          0.219086362515982043995534934228163, 0.269266719309996355091226921569469,
          0.295524224714752870173892994651338]
const
  xgk15 = [0.991455371120812639206854697526329, 0.949107912342758524526189684047851,
           0.864864423359769072789712788640926, 0.741531185599394439863864773280788,
           0.586087235467691130294144845693013, 0.405845151377397166906606412076961,
           0.207784955007898467600689403773245, 0.000000000000000000000000000000000]
  wgk15 = [0.022935322010529224963732008058970, 0.063092092629978553290700663189204,
           0.104790010322250183839876322541518, 0.140653259715525918745189590510238,
           0.169004726639267902826583426598550, 0.190350578064785409913256402421014,
           0.204432940075298892414161999234649, 0.209482141084727828012999174891714]
  wg15 = [0.0, 0.129484966168869693270611432679082, 0.0, 0.279705391489276667901467771423780,
          0.0, 0.381830050505118944950369775488975, 0.0, 0.417959183673469387755102040816327]

type
  NqFun = proc (x: float64): float64
  QRule = proc (a, b: float64): tuple[res, err, resabs, resasc: float64]

proc qk21(f: NqFun; a, b: float64): tuple[res, err, resabs, resasc: float64] =
  let centr = 0.5 * (a + b)
  let hlgth = 0.5 * (b - a)
  let dhlgth = abs(hlgth)
  var fv1, fv2: array[10, float64]
  var resg = 0.0
  let fc = f(centr)
  var resk = wgk21[10] * fc
  var resabs = abs(resk)
  for j in 1 .. 5:
    let jtw = 2 * j
    let absc = hlgth * xgk21[jtw - 1]
    let fval1 = f(centr - absc)
    let fval2 = f(centr + absc)
    fv1[jtw - 1] = fval1
    fv2[jtw - 1] = fval2
    let fsum = fval1 + fval2
    resg = resg + wg10[j - 1] * fsum
    resk = resk + wgk21[jtw - 1] * fsum
    resabs = resabs + wgk21[jtw - 1] * (abs(fval1) + abs(fval2))
  for j in 1 .. 5:
    let jtwm1 = 2 * j - 1
    let absc = hlgth * xgk21[jtwm1 - 1]
    let fval1 = f(centr - absc)
    let fval2 = f(centr + absc)
    fv1[jtwm1 - 1] = fval1
    fv2[jtwm1 - 1] = fval2
    let fsum = fval1 + fval2
    resk = resk + wgk21[jtwm1 - 1] * fsum
    resabs = resabs + wgk21[jtwm1 - 1] * (abs(fval1) + abs(fval2))
  let reskh = resk * 0.5
  var resasc = wgk21[10] * abs(fc - reskh)
  for j in 0 .. 9:
    resasc = resasc + wgk21[j] * (abs(fv1[j] - reskh) + abs(fv2[j] - reskh))
  result.res = resk * hlgth
  resabs = resabs * dhlgth
  resasc = resasc * dhlgth
  var abserr = abs((resk - resg) * hlgth)
  if resasc != 0.0 and abserr != 0.0:
    abserr = resasc * min(1.0, fpow(200.0 * abserr / resasc, 1.5))
  if resabs > qUflow / (50.0 * qEpmach): abserr = max((qEpmach * 50.0) * resabs, abserr)
  result.err = abserr
  result.resabs = resabs
  result.resasc = resasc

proc qk15i(f: NqFun; boun: float64; inf: int; a, b: float64): tuple[res, err, resabs, resasc: float64] =
  let dinf = float64(min(1, inf))
  let centr = 0.5 * (a + b)
  let hlgth = 0.5 * (b - a)
  var tabsc1 = boun + dinf * (1.0 - centr) / centr
  var fval1 = f(tabsc1)
  if inf == 2: fval1 = fval1 + f(-tabsc1)
  let fc = (fval1 / centr) / centr
  var resg = wg15[7] * fc
  var resk = wgk15[7] * fc
  var resabs = abs(resk)
  var fv1, fv2: array[7, float64]
  for j in 0 .. 6:
    let absc = hlgth * xgk15[j]
    let absc1 = centr - absc
    let absc2 = centr + absc
    let t1 = boun + dinf * (1.0 - absc1) / absc1
    let t2 = boun + dinf * (1.0 - absc2) / absc2
    var v1 = f(t1)
    var v2 = f(t2)
    if inf == 2: v1 = v1 + f(-t1)
    if inf == 2: v2 = v2 + f(-t2)
    v1 = (v1 / absc1) / absc1
    v2 = (v2 / absc2) / absc2
    fv1[j] = v1
    fv2[j] = v2
    let fsum = v1 + v2
    resg = resg + wg15[j] * fsum
    resk = resk + wgk15[j] * fsum
    resabs = resabs + wgk15[j] * (abs(v1) + abs(v2))
  let reskh = resk * 0.5
  var resasc = wgk15[7] * abs(fc - reskh)
  for j in 0 .. 6:
    resasc = resasc + wgk15[j] * (abs(fv1[j] - reskh) + abs(fv2[j] - reskh))
  result.res = resk * hlgth
  resasc = resasc * hlgth
  resabs = resabs * hlgth
  var abserr = abs((resk - resg) * hlgth)
  if resasc != 0.0 and abserr != 0.0:
    abserr = resasc * min(1.0, fpow(200.0 * abserr / resasc, 1.5))
  if resabs > qUflow / (50.0 * qEpmach): abserr = max((qEpmach * 50.0) * resabs, abserr)
  result.err = abserr
  result.resabs = resabs
  result.resasc = resasc

proc qpsrt(limit, last: int; maxerr: var int; ermax: var float64; elist: seq[float64];
           iord: var seq[int]; nrmax: var int) =
  block done:
    if last <= 2:
      iord[1] = 1
      iord[2] = 2
      break done
    let errmax = elist[maxerr]
    if nrmax != 1:
      let ido = nrmax - 1
      for i in 1 .. ido:
        let isucc = iord[nrmax - 1]
        if errmax <= elist[isucc]: break
        iord[nrmax] = isucc
        nrmax = nrmax - 1
    var jupbn = last
    if last > (limit div 2 + 2): jupbn = limit + 3 - last
    let errmin = elist[last]
    let jbnd = jupbn - 1
    let ibeg = nrmax + 1
    var i = ibeg
    var found = false
    if ibeg <= jbnd:
      while i <= jbnd:
        let isucc = iord[i]
        if errmax >= elist[isucc]:
          found = true
          break
        iord[i - 1] = isucc
        inc i
    if not found:
      iord[jbnd] = maxerr
      iord[jupbn] = last
      break done
    iord[i - 1] = maxerr
    var k = jbnd
    var placed = false
    for j in i .. jbnd:
      let isucc = iord[k]
      if errmin < elist[isucc]:
        iord[k + 1] = last
        placed = true
        break
      iord[k + 1] = isucc
      k = k - 1
    if not placed: iord[i] = last
  maxerr = iord[nrmax]
  ermax = elist[maxerr]

proc qelg(n: var int; epstab: var array[1 .. 52, float64]; res: var float64; abserr: var float64;
          res3la: var array[1 .. 3, float64]; nres: var int) =
  nres = nres + 1
  abserr = qOflow
  res = epstab[n]
  block finish:
    if n < 3: break finish
    const limexp = 50
    epstab[n + 2] = epstab[n]
    let newelm = (n - 1) div 2
    epstab[n] = qOflow
    let num = n
    var k1 = n
    block table:
      for i in 1 .. newelm:
        let k2 = k1 - 1
        let k3 = k1 - 2
        var r = epstab[k1 + 2]
        let e0 = epstab[k3]
        let e1 = epstab[k2]
        let e2 = r
        let e1abs = abs(e1)
        let delta2 = e2 - e1
        let err2 = abs(delta2)
        let tol2 = max(abs(e2), e1abs) * qEpmach
        let delta3 = e1 - e0
        let err3 = abs(delta3)
        let tol3 = max(e1abs, abs(e0)) * qEpmach
        if not (err2 > tol2 or err3 > tol3):
          res = r
          abserr = err2 + err3
          break finish
        let e3 = epstab[k1]
        epstab[k1] = e1
        let delta1 = e1 - e3
        let err1 = abs(delta1)
        let tol1 = max(e1abs, abs(e3)) * qEpmach
        var omit = err1 <= tol1 or err2 <= tol2 or err3 <= tol3
        var ss = 0.0
        if not omit:
          ss = 1.0 / delta1 + 1.0 / delta2 - 1.0 / delta3
          let epsinf = abs(ss * e1)
          if not (epsinf > 1e-4): omit = true
        if omit:
          n = i + i - 1
          break table
        r = e1 + 1.0 / ss
        epstab[k1] = r
        k1 = k1 - 2
        let error = err2 + abs(r - e2) + err3
        if not (error > abserr):
          abserr = error
          res = r
    if n == limexp: n = 2 * (limexp div 2) - 1
    var ib = if (num div 2) * 2 == num: 2 else: 1
    let ie = newelm + 1
    for i in 1 .. ie:
      let ib2 = ib + 2
      epstab[ib] = epstab[ib2]
      ib = ib2
    if num != n:
      var indx = num - n + 1
      for i in 1 .. n:
        epstab[i] = epstab[indx]
        indx = indx + 1
    if nres < 4:
      res3la[nres] = res
      abserr = qOflow
    else:
      abserr = abs(res - res3la[3]) + abs(res - res3la[2]) + abs(res - res3la[1])
      res3la[1] = res3la[2]
      res3la[2] = res3la[3]
      res3la[3] = res
  abserr = max(abserr, 5.0 * qEpmach * abs(res))

proc qags(rule: QRule; a, b: float64; epsabs, epsrel: float64; limit: int): tuple[res, err: float64, ier: int] =
  var alist = newSeq[float64](limit + 1)
  var blist = newSeq[float64](limit + 1)
  var rlist = newSeq[float64](limit + 1)
  var elist = newSeq[float64](limit + 1)
  var iord = newSeq[int](limit + 1)
  var rlist2: array[1 .. 52, float64]
  var res3la: array[1 .. 3, float64]
  var ier = 0
  var last = 0
  var res = 0.0
  var abserr = 0.0
  alist[1] = a
  blist[1] = b
  if epsabs <= 0.0 and epsrel < max(50.0 * qEpmach, 0.5e-28):
    return (0.0, 0.0, 6)
  var ierro = 0
  let first = rule(a, b)
  res = first.res
  abserr = first.err
  let defabs = first.resabs
  let resabs0 = first.resasc
  let dres = abs(res)
  var errbnd = max(epsabs, epsrel * dres)
  last = 1
  rlist[1] = res
  elist[1] = abserr
  iord[1] = 1
  if abserr <= 100.0 * qEpmach * defabs and abserr > errbnd: ier = 2
  if limit == 1: ier = 1
  if ier != 0 or (abserr <= errbnd and abserr != resabs0) or abserr == 0.0:
    return (res, abserr, (if ier > 2: ier - 1 else: ier))
  rlist2[1] = res
  var errmax = abserr
  var maxerr = 1
  var area = res
  var errsum = abserr
  abserr = qOflow
  var nrmax = 1
  var nres = 0
  var numrl2 = 2
  var ktmin = 0
  var extrap = false
  var noext = false
  var iroff1, iroff2, iroff3 = 0
  var ksgn = -1
  if dres >= (1.0 - 50.0 * qEpmach) * defabs: ksgn = 1
  var small, erlarg, ertest, correc = 0.0
  var whole = false
  block main:
    for L in 2 .. limit:
      last = L
      let a1 = alist[maxerr]
      let b1 = 0.5 * (alist[maxerr] + blist[maxerr])
      let a2 = b1
      let b2 = blist[maxerr]
      let erlast = errmax
      let p1 = rule(a1, b1)
      let p2 = rule(a2, b2)
      let area1 = p1.res
      let error1 = p1.err
      let defab1 = p1.resasc
      let area2 = p2.res
      let error2 = p2.err
      let defab2 = p2.resasc
      let area12 = area1 + area2
      let erro12 = error1 + error2
      errsum = errsum + erro12 - errmax
      area = area + area12 - rlist[maxerr]
      if not (defab1 == error1 or defab2 == error2):
        if not (abs(rlist[maxerr] - area12) > 1e-5 * abs(area12) or erro12 < 0.99 * errmax):
          if extrap: inc iroff2 else: inc iroff1
        if L > 10 and erro12 > errmax: inc iroff3
      rlist[maxerr] = area1
      rlist[L] = area2
      errbnd = max(epsabs, epsrel * abs(area))
      if iroff1 + iroff2 >= 10 or iroff3 >= 20: ier = 2
      if iroff2 >= 5: ierro = 3
      if L == limit: ier = 1
      if max(abs(a1), abs(b2)) <= (1.0 + 100.0 * qEpmach) * (abs(a2) + 1000.0 * qUflow): ier = 4
      if error2 > error1:
        alist[maxerr] = a2
        alist[L] = a1
        blist[L] = b1
        rlist[maxerr] = area2
        rlist[L] = area1
        elist[maxerr] = error2
        elist[L] = error1
      else:
        alist[L] = a2
        blist[maxerr] = b1
        blist[L] = b2
        elist[maxerr] = error1
        elist[L] = error2
      qpsrt(limit, L, maxerr, errmax, elist, iord, nrmax)
      if errsum <= errbnd:
        whole = true
        break main
      if ier != 0: break main
      if L == 2:
        small = abs(b - a) * 0.375
        erlarg = errsum
        ertest = errbnd
        rlist2[2] = area
        continue
      if noext: continue
      erlarg = erlarg - erlast
      if abs(b1 - a1) > small: erlarg = erlarg + erro12
      if not extrap:
        if abs(blist[maxerr] - alist[maxerr]) > small: continue
        extrap = true
        nrmax = 2
      if not (ierro == 3 or erlarg <= ertest):
        let id = nrmax
        var jupbnd = L
        if L > (2 + limit div 2): jupbnd = limit + 3 - L
        var larger = false
        for k in id .. jupbnd:
          maxerr = iord[nrmax]
          errmax = elist[maxerr]
          if abs(blist[maxerr] - alist[maxerr]) > small:
            larger = true
            break
          nrmax = nrmax + 1
        if larger: continue
      numrl2 = numrl2 + 1
      rlist2[numrl2] = area
      var reseps, abseps: float64
      qelg(numrl2, rlist2, reseps, abseps, res3la, nres)
      ktmin = ktmin + 1
      if ktmin > 5 and abserr < 1e-3 * errsum: ier = 5
      if abseps < abserr:
        ktmin = 0
        abserr = abseps
        res = reseps
        correc = erlarg
        ertest = max(epsabs, epsrel * abs(reseps))
        if abserr <= ertest: break main
      if numrl2 == 1: noext = true
      if ier == 5: break main
      maxerr = iord[1]
      errmax = elist[maxerr]
      nrmax = 1
      extrap = false
      small = small * 0.5
      erlarg = errsum
  var divergence = true
  if not whole:
    if abserr == qOflow:
      whole = true
    elif ier + ierro != 0:
      if ierro == 3: abserr = abserr + correc
      if ier == 0: ier = 3
      if res != 0.0 and area != 0.0:
        if abserr / abs(res) > errsum / abs(area): whole = true
      elif abserr > errsum: whole = true
      elif area == 0.0: divergence = false
    if not whole and divergence:
      if not (ksgn == -1 and max(abs(res), abs(area)) <= defabs * 0.01):
        if 0.01 > (res / area) or (res / area) > 100.0 or errsum > abs(area): ier = 6
  if whole:
    res = 0.0
    for k in 1 .. last: res = res + rlist[k]
    abserr = errsum
  if ier > 2: ier = ier - 1
  (res, abserr, ier)

const
  tsBaseSteps = 8
  tsMinLevel = 2
  tsMaxLevel = 10

const tsNearEnd = 9.5367431640625e-07
const tsH0 = 0.7638058898430271

proc tsPairs(k: int; h0: float64): tuple[xjc, wj: seq[float64]] =
  let h = h0 / float64(1 shl k)
  let mx = tsBaseSteps * (1 shl k)
  let pi2 = PI / 2.0
  var j = if k == 0: 0 else: 1
  let step = if k == 0: 1 else: 2
  while j <= mx:
    let jh = float64(j) * h
    let u1 = pi2 * fcosh(jh)
    let u2 = pi2 * fsinh(jh)
    let c2 = fcosh(u2)
    var w = u1 / (c2 * c2)
    let xc = 1.0 / (fexp(u2) * c2)
    if k == 0 and j == 0: w = w / 2.0
    result.xjc.add xc
    result.wj.add w
    j += step

proc pairwiseSum(a: openArray[float64]): float64 =
  let n = a.len
  if n < 8:
    result = 0.0
    for v in a: result = result + v
  elif n <= 128:
    var r: array[8, float64]
    for j in 0 .. 7: r[j] = a[j]
    var i = 8
    while i < n - (n mod 8):
      for j in 0 .. 7: r[j] = r[j] + a[i + j]
      i += 8
    result = ((r[0] + r[1]) + (r[2] + r[3])) + ((r[4] + r[5]) + (r[6] + r[7]))
    while i < n:
      result = result + a[i]
      inc i
  else:
    var n2 = n div 2
    n2 -= n2 mod 8
    result = pairwiseSum(a.toOpenArray(0, n2 - 1)) + pairwiseSum(a.toOpenArray(n2, n - 1))

type TsOut = object
  res, err: float64
  converged: bool
  level: int
  inside: string

proc tanhSinh(f: NqFun; v: string; a0, b0: float64; rtol, atol: float64): TsOut =
  var a = a0
  var b = b0
  if a == b: return TsOut(res: 0.0, err: 0.0, converged: true, level: -1)
  var negative = false
  if b < a:
    swap(a, b)
    negative = true
  let abinf = a == -Inf and b == Inf
  if abinf:
    a = -1.0
    b = 1.0
  let ainf = a == -Inf
  if ainf: (a, b) = (-b, -a)
  let binf = b == Inf
  let aStart = a
  if binf:
    a = 0.0
    b = 1.0
  let eps = qEpmach
  var levels: seq[tuple[xjc, wj: seq[float64]]]
  for k in 0 .. tsMaxLevel: levels.add tsPairs(k, tsH0)
  var sk: seq[float64]
  var xr0 = -Inf
  var fr0 = NaN
  var wr0 = 0.0
  var xl0 = Inf
  var fl0 = NaN
  var wl0 = 0.0
  var sn = 0.0
  var fjwjAll: seq[tuple[right, left: seq[float64]]]
  let alpha = (b - a) / 2.0
  for n in tsMinLevel .. tsMaxLevel:
    let h = tsH0 / float64(1 shl n)
    let first = n == tsMinLevel
    var ks: seq[int]
    if first:
      for k in 0 .. n: ks.add k
    else: ks = @[n]
    var xs, fs, ws: array[2, seq[float64]]
    var valid: array[2, seq[bool]]
    var lev: array[2, seq[int]]
    var whys: array[2, seq[string]]
    var near: array[2, seq[bool]]
    for k in ks:
      let (xjc, wj) = levels[k]
      for side in 0 .. 1:
        for i in 0 ..< xjc.len:
          let t = if side == 0: -alpha * xjc[i] + b else: alpha * xjc[i] + a
          var w = wj[i] * alpha
          if t <= a or t >= b: w = 0.0
          var fv = NaN
          var why = ""
          if w != 0.0:
            var x = t
            if abinf: x = t / (1.0 - t * t)
            if binf: x = 1.0 / t - 1.0 + aStart
            if ainf: x = -x
            try:
              fv = f(x)
            except RtError as e:
              fv = NaN
              why = "at " & v & " = " & $newFloat(x) & ": " & e.msg.strip(leading = false, chars = {'.'})
            if why.len == 0 and not (fv == fv and abs(fv) != Inf):
              why = "at " & v & " = " & $newFloat(x) & " it is " & $newFloat(fv)
            if abinf: fv = fv * ((1.0 + t * t) / ((1.0 - t * t) * (1.0 - t * t)))
            if binf: fv = fv * fpow(t, -2.0)
          xs[side].add t
          fs[side].add fv
          ws[side].add w
          valid[side].add(w != 0.0 and fv == fv and abs(fv) != Inf)
          lev[side].add k
          whys[side].add why
          near[side].add(xjc[i] < tsNearEnd)
    block:
      var bi = -1
      for i in 0 ..< xs[0].len:
        if valid[0][i] and (bi < 0 or xs[0][i] > xs[0][bi]): bi = i
      if bi >= 0 and xs[0][bi] > xr0:
        xr0 = xs[0][bi]
        fr0 = fs[0][bi]
        wr0 = ws[0][bi]
      var li = -1
      for i in 0 ..< xs[1].len:
        if valid[1][i] and (li < 0 or xs[1][i] < xs[1][li]): li = i
      if li >= 0 and xs[1][li] < xl0:
        xl0 = xs[1][li]
        fl0 = fs[1][li]
        wl0 = ws[1][li]
    for side in 0 .. 1:
      for i in 0 ..< xs[side].len:
        if whys[side][i].len > 0:
          let inside = if side == 0: xs[side][i] <= xr0 else: xs[side][i] >= xl0
          if inside or not near[side][i]:
            return TsOut(res: NaN, converged: false, level: n, inside: whys[side][i])
    var terms: tuple[right, left: seq[float64]]
    var levelTerms = newSeq[tuple[right, left: seq[float64]]](ks.len)
    for side in 0 .. 1:
      for i in 0 ..< xs[side].len:
        if not valid[side][i]: fs[side][i] = (if side == 0: fr0 else: fl0)
        let tw = fs[side][i] * ws[side][i]
        let li = lev[side][i] - ks[0]
        if side == 0:
          terms.right.add tw
          levelTerms[li].right.add tw
        else:
          terms.left.add tw
          levelTerms[li].left.add tw
    let d4 = max(abs(fl0 * wl0), abs(fr0 * wr0))
    sn = pairwiseSum(terms.right & terms.left) * h
    if sk.len > 0: sn = sk[^1] / 2.0 + sn
    for lt in levelTerms: fjwjAll.add lt
    if first:
      for back in [1, 2]:
        var all: seq[float64]
        for k in 0 .. n - back: all.add fjwjAll[k].right
        for k in 0 .. n - back: all.add fjwjAll[k].left
        let hb = h * float64(1 shl back)
        sk.insert(pairwiseSum(all) * hb, 0)
    let snm2 = sk[^2]
    let snm1 = sk[^1]
    let d1 = abs(sn - snm1)
    let d2 = abs(sn - snm2)
    var mx = 0.0
    for v in terms.right: mx = max(mx, abs(v))
    for v in terms.left: mx = max(mx, abs(v))
    let d3 = eps * mx
    let d5 = eps * abs(sn)
    let tmp = if d1 > 0.0: fpow(d1, fln(d1) / fln(d2)) else: 0.0
    let aerr = min(max(max(max(tmp, d1 * d1), max(d3, d4)), d5), d1)
    let rerr = aerr / abs(sn)
    if sn != sn or abs(sn) == Inf:
      return TsOut(res: sn, err: aerr, converged: false, level: n)
    if rerr < rtol or aerr < atol:
      return TsOut(res: (if negative: -sn else: sn), err: aerr, converged: true, level: n)
    sk.add sn
  TsOut(res: (if negative: -sn else: sn), err: 0.0, converged: false, level: tsMaxLevel)

proc numericIntegral(rt: Runtime; n: Node; sc: Scope): Value =
  let where = writtenOf(n)
  let m = n.intMethod
  if n.intForm != ifDefinite:
    fail(where & ": a named method integrates between bounds; " &
         "write the region's bounds as integrals inside each other.")
  let v = n.intVar
  var rtol = nqRtol
  var atol = nqAtol
  if n.intOpts != nil:
    let o = n.intOpts
    let r = rt.eval(o.kids[0], sc)
    let t = rt.eval(o.kids[1], sc)
    rtol = toFloat(r)
    atol = toFloat(t)
  if not (rtol >= 0.0 and atol >= 0.0 and rtol < Inf and atol < Inf) or (rtol == 0.0 and atol == 0.0):
    fail(where & ": a method's tolerances (rtol, atol) are numbers 0 or above, not both 0.")
  if m == "GaussKronrod" and atol <= 0.0 and rtol < max(50.0 * qEpmach, 0.5e-28):
    fail(where & ": \\texttt{GaussKronrod} takes an rtol of at least 50 times 2^-52 " &
         "(1.1102230246251565e-14) when its atol is 0.")
  proc infSign(x: Node): int =
    if x.kind == nSym and x.sym == "\\infty": return 1
    if x.kind == nNeg and x.kids.len == 1: return -infSign(x.kids[0])
    0
  proc boundOf(x: Node): float64 =
    let s = infSign(x)
    if s != 0: return float64(s) * Inf
    let bv = rt.eval(x, sc)
    if bv.kind notin {vkInt, vkFloat}:
      fail(where & ": its bound " & writtenOf(x) & " is not a number.")
    toFloat(bv)
  let a = boundOf(n.kids[0])
  let b = boundOf(n.kids[1])
  if a != a or b != b: fail(where & ": a bound is not a number.")
  let body = n.kids[2]
  let local = newScope(sc)
  let names = iterNames(v)
  let f: NqFun = proc (x: float64): float64 =
    let xv = newFloat(x)
    for nm in names: local.define(nm, xv)
    let r = rt.eval(body, local)
    if r.kind notin {vkInt, vkFloat}:
      fail("it is " & r.oldKindName & ", not a number.")
    let y = toFloat(r)
    if m == "GaussKronrod" and (y != y or abs(y) == Inf):
      fail("it is " & $newFloat(y) & ", not a finite number.")
    y
  case m
  of "GaussKronrod":
    if a == b: return newFloat(0.0)
    let fb = f
    let f: NqFun = proc (x: float64): float64 =
      try:
        fb(x)
      except RtError as e:
        if e.msg.startsWith("The integral by"): raise
        fail("The integral by \\texttt{GaussKronrod} could not be worked out: " & where & ": its body gives no number " &
             "at " & v & " = " & $newFloat(x) & ": " & e.msg.strip(leading = false, chars = {'.'}) & ".")
    var (lo, hi) = (a, b)
    let flip = b < a
    if flip: swap(lo, hi)
    var q: tuple[res, err: float64, ier: int]
    if lo > -Inf and hi < Inf:
      q = qags(proc (x, y: float64): tuple[res, err, resabs, resasc: float64] = qk21(f, x, y),
               lo, hi, atol, rtol, gkLimit)
    else:
      let (bound, inf) = if lo == -Inf and hi == Inf: (0.0, 2)
                         elif hi == Inf: (lo, 1)
                         else: (hi, -1)
      q = qags(proc (x, y: float64): tuple[res, err, resabs, resasc: float64] = qk15i(f, bound, inf, x, y),
               0.0, 1.0, atol, rtol, gkLimit)
    let why = case q.ier
              of 0: ""
              of 1: "it did not come within its tolerances in " & $gkLimit & " pieces"
              of 2: "roundoff kept it from coming within its tolerances"
              of 3: "the body behaves too badly at a point inside the range"
              of 4: "its extrapolation did not converge"
              of 5: "the integral is probably divergent, or converges too slowly"
              else: "its input was not valid"
    if why.len > 0:
      fail("The integral by \\texttt{GaussKronrod} could not be worked out: " & where & ": " & why &
           " (QUADPACK's code " & $q.ier & "; its sum so far " & $newFloat(if flip: -q.res else: q.res) &
           ", its error estimate " & $newFloat(q.err) & ").")
    newFloat(if flip: -q.res else: q.res)
  of "TanhSinh":
    let r = tanhSinh(f, v, a, b, rtol, atol)
    if r.inside.len > 0:
      fail("The integral by \\texttt{TanhSinh} could not be worked out: " & where & ": its body gives no number " &
           "inside the range, not near an end: " & r.inside & ".")
    if not r.converged:
      if r.res != r.res or abs(r.res) == Inf:
        fail("The integral by \\texttt{TanhSinh} could not be worked out: " & where & ": its sum is not a finite " &
             "number (at level " & $r.level & ").")
      fail("The integral by \\texttt{TanhSinh} could not be worked out: " & where & ": it did not come within its " &
           "tolerances by level " & $tsMaxLevel & " (its sum then " & $newFloat(r.res) & ").")
    newFloat(r.res)
  else:
    fail(where & ": \\texttt{" & m & "} is not a method of an integral.")
