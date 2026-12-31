proc statName(name: string): string =
  if name.startsWith("\\"): name else: "\\operatorname{" & name & "}"

proc statItems(v: Value; what, place: string): seq[Value] =
  if v.isList: return v.items
  if v.single: return @[unflag(v)]
  fail(what & (if what.endsWith("{mode}"): " takes a list; " else: " takes a list of numbers; ") & place & " is " & kindText(v) & ".")

proc statNums(v: Value; what, place: string; least: int): seq[Value] =
  result = statItems(v, what, place)
  for x in result:
    if not x.isNumeric:
      fail(what & " takes a list of numbers; " & place & " holds " & kindText(x) & ".")
    if not finiteNum(x):
      fail(what & " takes finite numbers; " & place & " holds " & $x & ".")
  if result.len < least:
    fail(what & " needs at least " & $least & " value" & (if least == 1: "" else: "s") & "; " &
         place & " has " & $result.len & ".")

proc scaled(xs: seq[Value]): tuple[ms: seq[BigInt], e: int] =
  var ds = newSeqOfCap[tuple[m: BigInt, e: int]](xs.len)
  var e = high(int)
  for x in xs:
    let v = numOf(x)
    let d: tuple[m: BigInt, e: int] = if v.kind == vkInt: (bigOf(v), 0) else: decompose(v.f)
    ds.add d
    if not d.m.isZero: e = min(e, d.e)
  if e == high(int): e = 0
  for d in ds: result.ms.add(if d.m.isZero: d.m else: d.m shl (d.e - e))
  result.e = e

proc bsum(xs: openArray[BigInt]): BigInt =
  result = toBig(0)
  for x in xs: result = result + x

proc bi(i: int): BigInt = toBig(int64(i))

proc sqrtQ(n, d: BigInt): float64 =
  if n.isZero: return 0.0
  let t = bitLen(n) - bitLen(d)
  let k = max(0, (140 - t) div 2 + 1)
  let (q, r) = divmod(n shl (2 * k), d)
  let s = isqrt(q)
  let exact = r.isZero and s * s == q
  roundQuotient(s * toBig(2) + toBig(if exact: 0 else: 1), toBig(2), -k)

proc signedSqrt(sign: int; n, d: BigInt): Value =
  let r = sqrtQ(n, d)
  newFloat(if sign < 0: -r else: r)

proc noSpread(what, place: string) {.noreturn.} =
  fail(what & ": " & place & " has no spread (every value is the same), and " & what &
       " divides by it.")

proc sameLengths(what: string; a, b: seq[Value]) =
  if a.len != b.len:
    fail(what & " takes two lists of the same length; they have " & $a.len & " and " &
         $b.len & " values.")

proc meanOf(what: string; v: Value): Value =
  let xs = statNums(v, what, "its list", 1)
  let (ms, e) = scaled(xs)
  newFloat(roundQuotient(bsum(ms), bi(xs.len), e))

proc varianceOf(what: string; v: Value): Value =
  let xs = statNums(v, what, "its list", 2)
  let n = bi(xs.len)
  let (ms, e) = scaled(xs)
  var a = toBig(0)
  var b = toBig(0)
  for m in ms:
    a = a + m
    b = b + m * m
  newFloat(roundQuotient(n * b - a * a, n * (n - toBig(1)), 2 * e))

proc covarianceOf(what: string; vx, vy: Value): Value =
  let xs = statNums(vx, what, "its first list", 2)
  let ys = statNums(vy, what, "its second list", 2)
  sameLengths(what, xs, ys)
  let n = bi(xs.len)
  let (mx, ex) = scaled(xs)
  let (my, ey) = scaled(ys)
  var c = toBig(0)
  for i in 0 ..< xs.len: c = c + mx[i] * my[i]
  newFloat(roundQuotient(n * c - bsum(mx) * bsum(my), n * (n - toBig(1)), ex + ey))

proc pearsonInts(what: string; mx, my: seq[BigInt]): Value =
  let n = bi(mx.len)
  var c, bx, by = toBig(0)
  for i in 0 ..< mx.len:
    c = c + mx[i] * my[i]
    bx = bx + mx[i] * mx[i]
    by = by + my[i] * my[i]
  let ax = bsum(mx)
  let ay = bsum(my)
  let num = n * c - ax * ay
  let vx = n * bx - ax * ax
  let vy = n * by - ay * ay
  if vx.isZero: noSpread(what, "its first list")
  if vy.isZero: noSpread(what, "its second list")
  signedSqrt(num.sign, num * num, vx * vy)

proc pearsonOf(what: string; vx, vy: Value): Value =
  let xs = statNums(vx, what, "its first list", 2)
  let ys = statNums(vy, what, "its second list", 2)
  sameLengths(what, xs, ys)
  pearsonInts(what, scaled(xs).ms, scaled(ys).ms)

proc doubledRanks(xs: seq[Value]): seq[BigInt] =
  var idx = newSeq[int](xs.len)
  for i in 0 ..< xs.len: idx[i] = i
  idx.sort(proc (a, b: int): int =
    let c = cmpNum(xs[a], xs[b])
    if c != 0: c else: cmp(a, b))
  result = newSeq[BigInt](xs.len)
  var i = 0
  while i < idx.len:
    var j = i
    while j + 1 < idx.len and cmpNum(xs[idx[j + 1]], xs[idx[i]]) == 0: inc j
    for k in i .. j: result[idx[k]] = bi(i + j + 2)
    i = j + 1

proc spearmanOf(what: string; vx, vy: Value): Value =
  let xs = statNums(vx, what, "its first list", 2)
  let ys = statNums(vy, what, "its second list", 2)
  sameLengths(what, xs, ys)
  pearsonInts(what, doubledRanks(xs), doubledRanks(ys))

proc kendallOf(what: string; vx, vy: Value; variant: char): Value =
  let xs = statNums(vx, what, "its first list", 2)
  let ys = statNums(vy, what, "its second list", 2)
  sameLengths(what, xs, ys)
  let n = xs.len
  var conc, disc, tx, ty = 0
  for i in 0 ..< n:
    for j in i + 1 ..< n:
      let a = cmpNum(xs[i], xs[j])
      let b = cmpNum(ys[i], ys[j])
      if a == 0: inc tx
      if b == 0: inc ty
      if a != 0 and b != 0:
        if a == b: inc conc else: inc disc
  let s = bi(conc - disc)
  case variant
  of 'a': newFloat(roundQuotient(s * toBig(2), bi(n) * bi(n - 1), 0))
  of 'b':
    let n0 = n * (n - 1) div 2
    if n0 - tx == 0: noSpread(what, "its first list")
    if n0 - ty == 0: noSpread(what, "its second list")
    signedSqrt(s.sign, s * s, bi(n0 - tx) * bi(n0 - ty))
  else:
    var u = 0
    var dx, dy: seq[Value]
    for x in xs:
      var seen = false
      for d in dx:
        if cmpNum(d, x) == 0: seen = true
      if not seen: dx.add x
    for y in ys:
      var seen = false
      for d in dy:
        if cmpNum(d, y) == 0: seen = true
      if not seen: dy.add y
    u = min(dx.len, dy.len)
    if u < 2: noSpread(what, (if dx.len < 2: "its first list" else: "its second list"))
    newFloat(roundQuotient(toBig(2) * bi(u) * s, bi(n) * bi(n) * bi(u - 1), 0))

proc sortedQ(xs: seq[Value]): seq[Q] =
  var ys = xs
  ys.sort(proc (a, b: Value): int = cmpNum(a, b))
  for y in ys: result.add qOf(y)

proc percentileQ(vals: seq[Q]; p: Q): Q =
  let n = vals.len
  let h = qi(bi(n - 1)) * p / qi(toBig(100))
  let lo = floorDivMod(h.n, h.d).q
  let l = int(lo.toInt64)
  let frac = h - qi(lo)
  let hi = min(l + 1, n - 1)
  vals[l] + frac * (vals[hi] - vals[l])

proc percentArg(what: string; v: Value): Q =
  if v.kind notin {vkInt, vkFloat} or not finiteNum(v):
    fail(what & " takes a percentage from 0 to 100; it was given " & kindText(v) & ".")
  let p = qOf(v)
  if p.n.isNeg or cmpQ(p, qi(toBig(100))) > 0:
    fail(what & " takes a percentage from 0 to 100; it was given " & $v & ".")
  p

proc momentsD(xs: seq[Value]): tuple[n: BigInt, d2, d3, d4: BigInt] =
  let (ms, _) = scaled(xs)
  let n = bi(xs.len)
  let a = bsum(ms)
  result.n = n
  result.d2 = toBig(0)
  result.d3 = toBig(0)
  result.d4 = toBig(0)
  for m in ms:
    let d = n * m - a
    let d2 = d * d
    result.d2 = result.d2 + d2
    result.d3 = result.d3 + d2 * d
    result.d4 = result.d4 + d2 * d2

proc skewnessOf(what: string; v: Value): Value =
  let xs = statNums(v, what, "its list", 3)
  let (n, d2, d3, _) = momentsD(xs)
  if d2.isZero: noSpread(what, "its list")
  let n2 = n - toBig(2)
  signedSqrt(d3.sign, n * n * (n - toBig(1)) * d3 * d3, n2 * n2 * d2 * d2 * d2)

proc kurtosisOf(what: string; v: Value): Value =
  let xs = statNums(v, what, "its list", 4)
  let (n, d2, _, d4) = momentsD(xs)
  if d2.isZero: noSpread(what, "its list")
  let g2 = qmake(n * d4, d2 * d2) - qi(toBig(3))
  let r = (qi(n + toBig(1)) * g2 + qi(toBig(6))) * qi(n - toBig(1)) /
          qi((n - toBig(2)) * (n - toBig(3)))
  qFloat(r)

proc modeOf(what: string; v: Value): Value =
  let xs = statItems(v, what, "its argument")
  if xs.len == 0: fail(what & " needs at least 1 value; its list has 0.")
  var uniq = 0
  var order: seq[string]
  var first = initTable[string, Value]()
  var count = initTable[string, int]()
  for x in xs:
    let k = valueKey(x, uniq)
    if k notin count:
      order.add k
      first[k] = x
      count[k] = 0
    count[k] = count[k] + 1
  var most = 0
  for k in order: most = max(most, count[k])
  var res: seq[Value]
  for k in order:
    if count[k] == most: res.add first[k]
  newList(res)

proc chisqOf(what: string; args: seq[Value]): Value =
  let os = statNums(args[0], what, "its first list", 1)
  var es: seq[Q]
  if args.len == 2:
    let ev = statNums(args[1], what, "its second list", 1)
    sameLengths(what, os, ev)
    for e in ev: es.add qOf(e)
  else:
    var total = qzero()
    for o in os: total = total + qOf(o)
    let e = total / qi(bi(os.len))
    for _ in os: es.add e
  var s = qzero()
  for i in 0 ..< os.len:
    if es[i].n.sign <= 0:
      fail(what & ": an expected count must be above 0; it is " & $qFloat(es[i]) & ".")
    let d = qOf(os[i]) - es[i]
    s = s + d * d / es[i]
  qFloat(s)

proc anovaOf(what: string; args: seq[Value]): Value =
  var groups: seq[seq[Q]]
  var total = qzero()
  var nAll = 0
  for gi, g in args:
    let xs = statNums(g, what, "group " & $(gi + 1), 1)
    var qs: seq[Q]
    for x in xs:
      qs.add qOf(x)
      total = total + qs[^1]
    nAll += xs.len
    groups.add qs
  let k = groups.len
  if nAll <= k:
    fail(what & " needs more values than groups (" & $nAll & " values in " & $k & " groups).")
  let grand = total / qi(bi(nAll))
  var ssb, ssw = qzero()
  for qs in groups:
    var s = qzero()
    for q in qs: s = s + q
    let m = s / qi(bi(qs.len))
    let d = m - grand
    ssb = ssb + qi(bi(qs.len)) * d * d
    for q in qs:
      let e = q - m
      ssw = ssw + e * e
  if ssw.isZero:
    fail(what & ": no group has any spread within it, and F divides by it.")
  qFloat((ssb / qi(bi(k - 1))) / (ssw / qi(bi(nAll - k))))

proc manovaOf(what: string; args: seq[Value]): Value =
  var groups: seq[seq[seq[Q]]]
  var p = -1
  for gi, g in args:
    let rows = statItems(g, what, "group " & $(gi + 1))
    if rows.len == 0: fail(what & ": group " & $(gi + 1) & " has no observations.")
    var obs: seq[seq[Q]]
    for r in rows:
      let vals = if r.isList: statNums(r, what, "an observation of group " & $(gi + 1), 1)
                 else: statNums(newList(@[r]), what, "group " & $(gi + 1), 1)
      if p < 0: p = vals.len
      elif vals.len != p:
        fail(what & ": every observation has the same number of variables; one has " & $vals.len &
             ", another " & $p & ".")
      var o: seq[Q]
      for v in vals: o.add qOf(v)
      obs.add o
    groups.add obs
  var nAll = 0
  var grand = newSeq[Q](p)
  for j in 0 ..< p: grand[j] = qzero()
  for obs in groups:
    nAll += obs.len
    for o in obs:
      for j in 0 ..< p: grand[j] = grand[j] + o[j]
  for j in 0 ..< p: grand[j] = grand[j] / qi(bi(nAll))
  var h = newSeq[seq[Q]](p)
  var t = newSeq[seq[Q]](p)
  for i in 0 ..< p:
    h[i] = newSeq[Q](p)
    t[i] = newSeq[Q](p)
    for j in 0 ..< p:
      h[i][j] = qzero()
      t[i][j] = qzero()
  for obs in groups:
    var m = newSeq[Q](p)
    for j in 0 ..< p:
      var s = qzero()
      for o in obs: s = s + o[j]
      m[j] = s / qi(bi(obs.len)) - grand[j]
    for i in 0 ..< p:
      for j in 0 ..< p:
        h[i][j] = h[i][j] + qi(bi(obs.len)) * m[i] * m[j]
    for o in obs:
      for i in 0 ..< p:
        for j in 0 ..< p:
          t[i][j] = t[i][j] + (o[i] - grand[i]) * (o[j] - grand[j])
  var a = t
  var b = h
  for c in 0 ..< p:
    var piv = -1
    for r in c ..< p:
      if not a[r][c].isZero:
        piv = r
        break
    if piv < 0:
      fail(what & ": the variables' total matrix of sums of squares and products is singular " &
           "(a variable is constant, or a combination of others, or there are too few observations).")
    swap(a[c], a[piv])
    swap(b[c], b[piv])
    let d = a[c][c]
    for j in 0 ..< p:
      a[c][j] = a[c][j] / d
      b[c][j] = b[c][j] / d
    for r in 0 ..< p:
      if r != c and not a[r][c].isZero:
        let f = a[r][c]
        for j in 0 ..< p:
          a[r][j] = a[r][j] - f * a[c][j]
          b[r][j] = b[r][j] - f * b[c][j]
  var tr = qzero()
  for i in 0 ..< p: tr = tr + b[i][i]
  qFloat(tr)

proc dyOfNum(v: Value): Dy =
  if v.kind == vkInt: Dy(m: bigOf(v), e: 0) else: dyF(v.f)

proc pvalueOf(what: string; rv, nv: Value): Value =
  if rv.kind notin {vkInt, vkFloat} or not finiteNum(rv):
    fail(what & "'s first argument is a correlation, a number from -1 to 1; it was given " &
         kindText(rv) & ".")
  if nv.kind != vkInt:
    fail(what & "'s second argument is the number of samples, an int; it was given " &
         kindText(nv) & ".")
  if nv.isBig or nv.i < 3:
    fail(what & " needs at least 3 samples (the test has n - 2 degrees of freedom); it was given " &
         $nv & ".")
  let r = dyOfNum(rv)
  let ar = if r.sgn < 0: -r else: r
  let c1 = cmpDy(ar, dy(1))
  if c1 > 0:
    fail(what & "'s first argument is a correlation, a number from -1 to 1; it was given " & $rv & ".")
  if c1 == 0: return newFloat(0.0)
  if ar.isZero: return newFloat(1.0)
  let nu = nv.i - 2
  proc slow(p: int): Iv =
    let w = p + 40 + bitLen(toBig(nu))
    let a = iv(ar)
    let q = ivSub(ivI(1), ivMul(a, a, w), w)
    let odd = nu mod 2 == 1
    proc next(t: Iv; j: int64): Iv =
      let (num, den) = if odd: (2 * j, 2 * j + 1) else: (2 * j - 1, 2 * j)
      ivDivInt(ivMul(ivMul(t, q, w), ivI(num), w), den, w)
    let tiny = Dy(m: toBig(1), e: -(w + 8))
    let first = if odd: (nu - 1) div 2 else: nu div 2
    var sum: Iv
    if cmpDy(q.hi, Dy(m: toBig(1), e: -1)) <= 0:
      var t = ivI(1)
      for j in 1 .. first: t = next(t, j)
      sum = ivI(0)
      var j = first
      while true:
        sum = ivAdd(sum, t, w)
        inc j
        t = next(t, j)
        let rest = ivScale2(t, 1)
        if cmpDy(rest.hi, Dy(m: sum.lo.m, e: sum.lo.e - (w + 8))) < 0 or cmpDy(rest.hi, tiny) < 0:
          sum = ivAdd(sum, Iv(lo: dy(0), hi: rest.hi), w)
          break
      if odd:
        let cq = ivSqrt(q, w)
        return ivDiv(ivScale2(ivMul(ivMul(a, cq, w), sum, w), 1), piIv(w), w)
      return ivMul(a, sum, w)
    let last = first - 1
    sum = ivI(0)
    var t = ivI(1)
    var j = 0'i64
    if last >= 0:
      while true:
        sum = ivAdd(sum, t, w)
        if j == last: break
        inc j
        t = next(t, j)
        let bound = ivMul(t, ivI(last - j + 1), w)
        if cmpDy(bound.hi, tiny) < 0:
          sum = ivAdd(sum, Iv(lo: dy(0), hi: bound.hi), w)
          break
    var big: Iv
    if not odd:
      big = ivMul(a, sum, w)
    else:
      let cq = ivSqrt(q, w)
      let theta = ivAtan(ivDiv(a, cq, w), w)
      var inner = theta
      if last >= 0: inner = ivAdd(theta, ivMul(ivMul(a, cq, w), sum, w), w)
      big = ivDiv(ivScale2(inner, 1), piIv(w), w)
    ivSub(ivI(1), big, w)
  for p in [64, 128, 256, 512, 1024, 2048, 4096, 8192]:
    var x: Iv
    try:
      x = slow(p)
    except IvError:
      continue
    if x.lo.sgn < 0: x.lo = dy(0)
    if cmpDy(x.hi, dy(1)) > 0: x.hi = dy(1)
    let lo = toFloatScaled(x.lo.m, x.lo.e)
    let hi = toFloatScaled(x.hi.m, x.hi.e)
    if cast[uint64](lo) == cast[uint64](hi): return newFloat(lo)
  fail(what & ": its value could not be settled to one f64.")

proc statsBuiltin(name: string; args: seq[Value]; handled: var bool): Value =
  handled = true
  let what = statName(name)
  qWhat = what
  case name
  of "\\operatorname{pvalue}":
    pvalueOf(what, args[0], args[1])
  of "\\mathds{E}": meanOf(what, args[0])
  of "\\operatorname{Var}", "\\operatorname{variance}": varianceOf(what, args[0])
  of "\\operatorname{Cov}", "\\operatorname{cov}":
    covarianceOf(what, args[0], args[1])
  of "\\operatorname{Pearson}", "\\operatorname{pearson}", "\\operatorname{Cor}", "\\operatorname{cor}":
    pearsonOf(what, args[0], args[1])
  of "\\operatorname{Spearman}", "\\operatorname{spearman}":
    spearmanOf(what, args[0], args[1])
  of "\\operatorname{KendallA}", "\\operatorname{kendallA}":
    kendallOf(what, args[0], args[1], 'a')
  of "\\operatorname{KendallB}", "\\operatorname{kendallB}":
    kendallOf(what, args[0], args[1], 'b')
  of "\\operatorname{KendallC}", "\\operatorname{kendallC}":
    kendallOf(what, args[0], args[1], 'c')
  of "\\operatorname{median}", "\\operatorname{Med}":
    let xs = statNums(args[0], what, "its list", 1)
    qFloat(percentileQ(sortedQ(xs), qi(toBig(50))))
  of "\\operatorname{percentile}", "\\operatorname{Percentile}":
    let xs = statNums(args[0], what, "its list", 1)
    qFloat(percentileQ(sortedQ(xs), percentArg(what, args[1])))
  of "\\operatorname{IQR}", "\\operatorname{iqr}":
    let xs = statNums(args[0], what, "its list", 1)
    let s = sortedQ(xs)
    qFloat(percentileQ(s, qi(toBig(75))) - percentileQ(s, qi(toBig(25))))
  of "\\operatorname{skewness}": skewnessOf(what, args[0])
  of "\\operatorname{kurtosis}": kurtosisOf(what, args[0])
  of "\\operatorname{mode}": modeOf(what, args[0])
  of "\\operatorname{chisq}": chisqOf(what, args)
  of "\\operatorname{ANOVA}": anovaOf(what, args)
  of "\\operatorname{MANOVA}": manovaOf(what, args)
  of "\\mathds{I}":
    newInt(if args[0].toBool: 1 else: 0)
  else:
    handled = false
    nil

const statsBuiltins* = [
  "\\mathds{E}", "\\operatorname{Var}", "\\operatorname{variance}", "\\operatorname{Cov}",
  "\\operatorname{cov}", "\\operatorname{Pearson}", "\\operatorname{pearson}",
  "\\operatorname{Cor}", "\\operatorname{cor}", "\\operatorname{Spearman}",
  "\\operatorname{spearman}", "\\operatorname{KendallA}", "\\operatorname{kendallA}",
  "\\operatorname{KendallB}", "\\operatorname{kendallB}", "\\operatorname{KendallC}",
  "\\operatorname{kendallC}", "\\operatorname{median}", "\\operatorname{Med}",
  "\\operatorname{percentile}", "\\operatorname{Percentile}", "\\operatorname{IQR}",
  "\\operatorname{iqr}", "\\operatorname{skewness}", "\\operatorname{kurtosis}",
  "\\operatorname{chisq}", "\\operatorname{ANOVA}", "\\operatorname{MANOVA}",
  "\\operatorname{pvalue}"]
