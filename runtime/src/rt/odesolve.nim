import std/math
import values, fmath

proc systemScaledNorm(v, y0, y1: seq[float64], rtol, atol: float64): float64 =
  var s = 0.0
  for i in 0 ..< v.len:
    let sc = atol + rtol * max(abs(y0[i]), abs(y1[i]))
    let q = v[i] / sc
    s += q * q
  return sqrt(s / max(1, v.len).float64)

type StepHook* = proc (t: float64; y: seq[float64])

proc systemRK4*(rates: proc (y: seq[float64]): seq[float64],
               y0: seq[float64], times: seq[float64]; sysName: string;
               onStep: StepHook = nil): seq[seq[float64]] =
  var y = y0
  result.add(y)
  proc stepped(a: seq[float64], s: float64, b: seq[float64]): seq[float64] =
    result = a
    for i in 0 ..< result.len: result[i] += s * b[i]
  for i in 1 ..< times.len:
    let h = times[i] - times[i-1]
    let k1 = rates(y)
    let k2 = rates(stepped(y, h / 2.0, k1))
    let k3 = rates(stepped(y, h / 2.0, k2))
    let k4 = rates(stepped(y, h, k3))
    for j in 0 ..< y.len:
      y[j] += h / 6.0 * (k1[j] + 2.0 * k2[j] + 2.0 * k3[j] + k4[j])
      if y[j] != y[j]: fail("System " & sysName & ": RK4 met a nan near t = " & $times[i] & ".")
    if onStep != nil: onStep(times[i], y)
    result.add(y)

const radauA = [
  [0.196815477223660425868386142991829890, -0.065535425850198388108522782569608692, 0.023770974348220152420408232107189663],
  [0.394424314739087276997411671458497581, 0.292073411665228463020502745897058999, -0.041548752125997930198186009884967441],
  [0.376403062700467275050075442369280795, 0.512485826188421613838813446519608094, 0.111111111111111111111111111111111111]]

proc radauLU(m: var seq[seq[float64]], piv: var seq[int]): bool =
  let n = m.len
  piv = newSeq[int](n)
  for i in 0 ..< n: piv[i] = i
  for k in 0 ..< n:
    var p = k
    for i in k + 1 ..< n:
      if abs(m[i][k]) > abs(m[p][k]): p = i
    if m[p][k] == 0.0: return false
    if p != k:
      swap(m[k], m[p])
      swap(piv[k], piv[p])
    for i in k + 1 ..< n:
      m[i][k] = m[i][k] / m[k][k]
      let f = m[i][k]
      if f != 0.0:
        for j in k + 1 ..< n:
          m[i][j] -= f * m[k][j]
  return true

proc radauSolveLU(m: seq[seq[float64]], piv: seq[int], b: seq[float64]): seq[float64] =
  let n = m.len
  result = newSeq[float64](n)
  for i in 0 ..< n: result[i] = b[piv[i]]
  for i in 0 ..< n:
    for j in 0 ..< i: result[i] -= m[i][j] * result[j]
  for i in countdown(n - 1, 0):
    for j in i + 1 ..< n: result[i] -= m[i][j] * result[j]
    result[i] = result[i] / m[i][i]

proc radauJacobian(rates: proc (y: seq[float64]): seq[float64],
                   y, f0: seq[float64]): seq[seq[float64]] =
  let n = y.len
  result = newSeq[seq[float64]](n)
  for i in 0 ..< n: result[i] = newSeq[float64](n)
  for j in 0 ..< n:
    let d = sqrt(2.220446049250313e-16) * max(1.0, abs(y[j]))
    var yp = y
    yp[j] += d
    let fp = rates(yp)
    for i in 0 ..< n:
      result[i][j] = (fp[i] - f0[i]) / d

proc radauStep(rates: proc (y: seq[float64]): seq[float64], y: seq[float64],
               h: float64, jac: seq[seq[float64]], rtol, atol: float64,
               ok: var bool): seq[float64] =
  ok = false
  let n = y.len
  let nn = 3 * n
  var m = newSeq[seq[float64]](nn)
  for r in 0 ..< nn: m[r] = newSeq[float64](nn)
  for bi in 0 ..< 3:
    for bj in 0 ..< 3:
      for i in 0 ..< n:
        for j in 0 ..< n:
          m[bi * n + i][bj * n + j] =
            (if bi == bj and i == j: 1.0 else: 0.0) - h * radauA[bi][bj] * jac[i][j]
  var piv: seq[int]
  if not radauLU(m, piv): return
  var z = newSeq[float64](nn)
  for it in 0 ..< 10:
    var fs: array[3, seq[float64]]
    for st in 0 ..< 3:
      var ys = y
      for i in 0 ..< n: ys[i] += z[st * n + i]
      fs[st] = rates(ys)
    var r = newSeq[float64](nn)
    for st in 0 ..< 3:
      for i in 0 ..< n:
        var acc = z[st * n + i]
        for t in 0 ..< 3: acc -= h * radauA[st][t] * fs[t][i]
        r[st * n + i] = -acc
    let dz = radauSolveLU(m, piv, r)
    var dn = 0.0
    for k in 0 ..< nn:
      z[k] += dz[k]
      let i = k mod n
      dn = max(dn, abs(dz[k]) / (atol + rtol * abs(y[i])))
    if dn != dn: return
    if dn <= 1e-2:
      result = y
      for i in 0 ..< n: result[i] += z[2 * n + i]
      ok = true
      return

proc noStep(sysName, solver: string; t: float64) =
  fail("System " & sysName & ": " & solver & " could not take a step near t = " & $t & ": one short enough for its " &
       "tolerances is too short to change t (a value may grow without end there).")

proc systemRadau*(rates: proc (y: seq[float64]): seq[float64],
                 y0, times: seq[float64], rtol, atol: float64,
                 sysName: string; onStep: StepHook = nil): seq[seq[float64]] =
  var y = y0
  result.add(y)
  var t = times[0]
  let f00 = rates(y)
  let d0 = systemScaledNorm(y, y, y, rtol, atol)
  let d1 = systemScaledNorm(f00, y, y, rtol, atol)
  var h = if d0 < 1e-5 or d1 < 1e-5: 1e-6 else: 0.01 * d0 / d1
  var attempts = 0
  for k in 1 ..< times.len:
    let tk = times[k]
    while t < tk:
      inc attempts
      if attempts > 1_000_000:
        fail(
          "System " & sysName & ": Radau IIA took over a million steps before t = " &
          $tk & "; the tolerance may be tighter than the model allows.")
      var hs = h
      var last = false
      if t + hs == t or hs < 1e-300: noStep(sysName, "Radau IIA", t)
      if t + hs >= tk:
        hs = tk - t
        last = true
      let f0 = rates(y)
      let jac = radauJacobian(rates, y, f0)
      var ok1, ok2, ok3 = false
      let big = radauStep(rates, y, hs, jac, rtol, atol, ok1)
      var half1, half2: seq[float64]
      if ok1: half1 = radauStep(rates, y, hs / 2.0, jac, rtol, atol, ok2)
      if ok1 and ok2: half2 = radauStep(rates, half1, hs / 2.0, jac, rtol, atol, ok3)
      if not (ok1 and ok2 and ok3):
        h = hs * 0.25
        continue
      var diff = newSeq[float64](y.len)
      for i in 0 ..< y.len: diff[i] = half2[i] - big[i]
      let err = systemScaledNorm(diff, y, half2, rtol, atol) / 31.0
      if err <= 1.0:
        y = half2
        t = if last: tk else: t + hs
        if onStep != nil: onStep(t, y)
        let fac = if err > 0.0: 0.9 * fpow(err, -1.0 / 6.0) else: 4.0
        h = hs * min(4.0, max(0.2, fac))
      else:
        h = hs * max(0.2, 0.9 * fpow(err, -1.0 / 6.0))
    result.add(y)

const dopA: array[12, array[12, float64]] = [
  [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [5.26001519587677318785587544488e-2, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [1.97250569845378994544595329183e-2, 5.91751709536136983633785987549e-2, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [2.95875854768068491816892993775e-2, 0.0, 8.87627564304205475450678981324e-2, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [2.41365134159266685502369798665e-1, 0.0, -8.84549479328286085344864962717e-1, 9.24834003261792003115737966543e-1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [3.7037037037037037037037037037e-2, 0.0, 0.0, 1.70828608729473871279604482173e-1, 1.25467687566822425016691814123e-1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [3.7109375e-2, 0.0, 0.0, 1.70252211019544039314978060272e-1, 6.02165389804559606850219397283e-2, -1.7578125e-2, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
  [3.70920001185047927108779319836e-2, 0.0, 0.0, 1.70383925712239993810214054705e-1, 1.07262030446373284651809199168e-1, -1.53194377486244017527936158236e-2, 8.27378916381402288758473766002e-3, 0.0, 0.0, 0.0, 0.0, 0.0],
  [6.24110958716075717114429577812e-1, 0.0, 0.0, -3.36089262944694129406857109825, -8.68219346841726006818189891453e-1, 2.75920996994467083049415600797e1, 2.01540675504778934086186788979e1, -4.34898841810699588477366255144e1, 0.0, 0.0, 0.0, 0.0],
  [4.77662536438264365890433908527e-1, 0.0, 0.0, -2.48811461997166764192642586468, -5.90290826836842996371446475743e-1, 2.12300514481811942347288949897e1, 1.52792336328824235832596922938e1, -3.32882109689848629194453265587e1, -2.03312017085086261358222928593e-2, 0.0, 0.0, 0.0],
  [-9.3714243008598732571704021658e-1, 0.0, 0.0, 5.18637242884406370830023853209, 1.09143734899672957818500254654, -8.14978701074692612513997267357, -1.85200656599969598641566180701e1, 2.27394870993505042818970056734e1, 2.49360555267965238987089396762, -3.0467644718982195003823669022, 0.0, 0.0],
  [2.27331014751653820792359768449, 0.0, 0.0, -1.05344954667372501984066689879e1, -2.00087205822486249909675718444, -1.79589318631187989172765950534e1, 2.79488845294199600508499808837e1, -2.85899827713502369474065508674, -8.87285693353062954433549289258, 1.23605671757943030647266201528e1, 6.43392746015763530355970484046e-1, 0.0]]
const dopB: array[12, float64] = [5.42937341165687622380535766363e-2, 0.0, 0.0, 0.0, 0.0, 4.45031289275240888144113950566, 1.89151789931450038304281599044, -5.8012039600105847814672114227, 3.1116436695781989440891606237e-1, -1.52160949662516078556178806805e-1, 2.01365400804030348374776537501e-1, 4.47106157277725905176885569043e-2]
const dopE3: array[13, float64] = [dopB[0] - 0.244094488188976377952755905512, dopB[1], dopB[2], dopB[3], dopB[4], dopB[5], dopB[6], dopB[7], dopB[8] - 0.733846688281611857341361741547, dopB[9], dopB[10], dopB[11] - 0.220588235294117647058823529412e-1, 0.0]
const dopE5: array[13, float64] = [0.1312004499419488073250102996e-1, 0.0, 0.0, 0.0, 0.0, -0.1225156446376204440720569753e+1, -0.4957589496572501915214079952, 0.1664377182454986536961530415e+1, -0.3503288487499736816886487290, 0.3341791187130174790297318841, 0.8192320648511571246570742613e-1, -0.2235530786388629525884427845e-1, 0.0]

proc systemDop853*(rates: proc (y: seq[float64]): seq[float64],
                  y0, times: seq[float64], rtol, atol: float64,
                  sysName: string; onStep: StepHook = nil): seq[seq[float64]] =
  let n = y0.len
  var y = y0
  result.add(y)
  var t = times[0]
  var f = rates(y)
  var d0, d1 = 0.0
  for i in 0 ..< n:
    let sc = atol + abs(y[i]) * rtol
    d0 += (y[i] / sc) * (y[i] / sc)
    d1 += (f[i] / sc) * (f[i] / sc)
  d0 = sqrt(d0 / max(1, n).float64)
  d1 = sqrt(d1 / max(1, n).float64)
  var h = if d0 < 1e-5 or d1 < 1e-5: 1e-6 else: 0.01 * d0 / d1
  var attempts = 0
  var k: array[13, seq[float64]]
  for kk in 1 ..< times.len:
    let tk = times[kk]
    while t < tk:
      inc attempts
      if attempts > 1_000_000:
        fail(
          "System " & sysName & ": DOP853 took over a million steps before t = " &
          $tk & "; the system may be stiff (try \\texttt{Radau}).")
      var hs = h
      var last = false
      if t + hs == t or hs < 1e-300: noStep(sysName, "DOP853", t)
      if t + hs >= tk:
        hs = tk - t
        last = true
      k[0] = f
      for st in 1 ..< 12:
        var ys = y
        for i in 0 ..< n:
          var acc = 0.0
          for j in 0 ..< st: acc += dopA[st][j] * k[j][i]
          ys[i] += hs * acc
        k[st] = rates(ys)
      var ynew = y
      for i in 0 ..< n:
        var acc = 0.0
        for j in 0 ..< 12: acc += dopB[j] * k[j][i]
        ynew[i] += hs * acc
      let fnew = rates(ynew)
      k[12] = fnew
      var e5, e3 = 0.0
      for i in 0 ..< n:
        let sc = atol + max(abs(y[i]), abs(ynew[i])) * rtol
        var a5, a3 = 0.0
        for j in 0 ..< 13:
          a5 += dopE5[j] * k[j][i]
          a3 += dopE3[j] * k[j][i]
        e5 += (a5 / sc) * (a5 / sc)
        e3 += (a3 / sc) * (a3 / sc)
      var err = 0.0
      if e5 != 0.0 or e3 != 0.0:
        err = abs(hs) * e5 / sqrt((e5 + 0.01 * e3) * n.float64)
      if err != err:
        fail(
          "System " & sysName & ": DOP853 met a nan near t = " & $t & ".")
      if err < 1.0:
        y = ynew
        f = fnew
        t = if last: tk else: t + hs
        if onStep != nil: onStep(t, y)
        h = hs * (if err == 0.0: 10.0 else: min(10.0, 0.9 * fpow(err, -1.0 / 8.0)))
      else:
        h = hs * max(0.2, 0.9 * fpow(err, -1.0 / 8.0))
    result.add(y)
