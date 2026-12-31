type Q = object
  n, d: BigInt

var qWhat {.threadvar.}: string

proc qguard(b: BigInt) =
  if bitLen(b) > maxIntBits:
    let what = if qWhat[0] in {'A'..'Z'}: qWhat[0].toLowerAscii & qWhat[1 .. ^1] else: qWhat
    fail("Working out " & what & " exactly needs numbers of more than " & $maxIntBits &
         " bits, more than an integer may have.")

proc qgcd(a, b: BigInt): BigInt =
  var x = abs(a)
  var y = abs(b)
  while not y.isZero:
    let r = divmod(x, y).r
    x = y
    y = r
  x

proc qmake(n, d: BigInt): Q =
  if n.isZero: return Q(n: toBig(0), d: toBig(1))
  var nn = n
  var dd = d
  if dd.isNeg:
    nn = -nn
    dd = -dd
  if not (dd == toBig(1)):
    let g = qgcd(nn, dd)
    if not (g == toBig(1)):
      nn = divmod(nn, g).q
      dd = divmod(dd, g).q
  qguard(nn)
  qguard(dd)
  Q(n: nn, d: dd)

proc qi(b: BigInt): Q = Q(n: b, d: toBig(1))
proc qzero(): Q = Q(n: toBig(0), d: toBig(1))
proc qone(): Q = Q(n: toBig(1), d: toBig(1))
proc isZero(a: Q): bool = a.n.isZero
proc isOneQ(a: Q): bool = a.n == toBig(1) and a.d == toBig(1)
proc `+`(a, b: Q): Q =
  if a.d == b.d and a.d == toBig(1):
    let s = a.n + b.n
    qguard(s)
    return Q(n: s, d: a.d)
  qmake(a.n * b.d + b.n * a.d, a.d * b.d)
proc `-`(a: Q): Q = Q(n: -a.n, d: a.d)
proc `-`(a, b: Q): Q = a + (-b)
proc `*`(a, b: Q): Q =
  if a.d == toBig(1) and b.d == toBig(1):
    let p = a.n * b.n
    qguard(p)
    return Q(n: p, d: a.d)
  qmake(a.n * b.n, a.d * b.d)
proc `/`(a, b: Q): Q = qmake(a.n * b.d, a.d * b.n)
proc cmpQ(a, b: Q): int = cmp(a.n * b.d, b.n * a.d)
proc absQ(a: Q): Q = Q(n: abs(a.n), d: a.d)

proc finiteNum(v: Value): bool =
  let x = numOf(v)
  x.kind == vkInt or (x.f == x.f and abs(x.f) != Inf)

proc qOf(v: Value): Q =
  let x = numOf(v)
  if x.kind == vkInt: return qi(bigOf(x))
  let (m, e) = decompose(x.f)
  if e >= 0: qi(m shl e) else: qmake(m, toBig(1) shl (-e))

proc qFloat(a: Q): Value = newFloat(roundQuotient(a.n, a.d, 0))

proc qValue(a: Q; allInt: bool): Value =
  if allInt and a.d == toBig(1): mkInt(a.n) else: qFloat(a)

proc allInts(xs: openArray[Value]): bool =
  for x in xs:
    if numOf(x).kind != vkInt: return false
  true

proc exactSum(terms: seq[tuple[a, b: Value]]; what: string): Value =
  var allInt = true
  var posInf, negInf = false
  for t in terms:
    let (a, b) = (numOf(t.a), numOf(t.b))
    if a.kind != vkInt or b.kind != vkInt: allInt = false
    if not finiteNum(a) or not finiteNum(b):
      let p = arith(boMul, a, b)
      if p.f > 0: posInf = true else: negInf = true
  if posInf and negInf: undefinedResult(what & ": inf plus -inf")
  if posInf: return newFloat(Inf)
  if negInf: return newFloat(-Inf)
  qWhat = what
  var s = qzero()
  for t in terms: s = s + qOf(t.a) * qOf(t.b)
  qValue(s, allInt)

proc newMat(r, c: int): seq[seq[Value]] =
  result = newSeq[seq[Value]](r)
  for i in 0 ..< r: result[i] = newSeq[Value](c)

proc isListOfLists(v: Value): bool =
  if not v.isList or v.items.len == 0: return false
  for it in v.items:
    if not it.isList: return false
  true

proc plural(n: int; word: string): string = $n & " " & word & (if n == 1: "" else: "s")

proc listText(v: Value): string =
  if v.isListOfLists: plural(v.items.len, "row") & " of " & plural(v.items[0].items.len, "entry").replace("entrys", "entries")
  elif v.isList: "a list of " & $v.items.len
  else: kindText(v)

proc rowsOf(v: Value; what: string): seq[seq[Value]] =
  if not v.isListOfLists:
    fail(what & " needs a matrix, a list of lists (each one a row); got " & listText(v) & ".")
  let n = v.items[0].items.len
  for i, r in v.items:
    if r.items.len != n:
      fail(what & ": a matrix's rows all have the same number of entries; row " & $(i + 1) &
           " has " & $r.items.len & ", row 1 has " & $n & ".")
    result.add r.items

proc transposed[T](m: seq[seq[T]]): seq[seq[T]] =
  let c = if m.len > 0: m[0].len else: 0
  result = newSeq[seq[T]](c)
  for j in 0 ..< c:
    result[j] = newSeq[T](m.len)
    for i in 0 ..< m.len: result[j][i] = m[i][j]

proc rowsValue(rows: seq[seq[Value]]): Value =
  var xs = newSeqOfCap[Value](rows.len)
  for r in rows: xs.add newList(r)
  newList(xs)

proc floatRows(rows: seq[seq[Q]]): Value =
  var xs: seq[Value]
  for r in rows:
    var row: seq[Value]
    for q in r: row.add qFloat(q)
    xs.add newList(row)
  newList(xs)

proc finiteEntries(m: seq[seq[Value]]; what: string): seq[seq[Q]] =
  qWhat = what
  for row in m:
    var r: seq[Q]
    for x in row:
      if not finiteNum(x):
        fail(what & " needs finite entries; the matrix has " & $numOf(x) & ".")
      r.add qOf(x)
    result.add r

proc allIntRows(m: seq[seq[Value]]): bool =
  for row in m:
    if not allInts(row): return false
  true

proc matrixOfRows*(rows: seq[seq[Value]]): Value =
  for i in 1 ..< rows.len:
    if rows[i].len != rows[0].len:
      fail("The rows of a matrix all have the same number of entries; row " & $(i + 1) &
           " has " & $rows[i].len & ", row 1 has " & $rows[0].len & ".")
  rowsValue(rows)

proc intIdentity(n: int): Value =
  var rows = newMat(n, n)
  for i in 0 ..< n:
    for j in 0 ..< n: rows[i][j] = newInt(if i == j: 1 else: 0)
  rowsValue(rows)

proc rrefQ(a: var seq[seq[Q]]): seq[int] =
  let m = a.len
  if m == 0: return
  let n = a[0].len
  var r = 0
  for col in 0 ..< n:
    if r >= m: break
    var p = -1
    for row in r ..< m:
      if not a[row][col].isZero:
        p = row
        break
    if p < 0: continue
    if p != r: swap(a[p], a[r])
    let piv = a[r][col]
    if not piv.isOneQ:
      for j in 0 ..< n: a[r][j] = a[r][j] / piv
    for row in 0 ..< m:
      if row != r and not a[row][col].isZero:
        let f = a[row][col]
        for j in 0 ..< n: a[row][j] = a[row][j] - f * a[r][j]
    result.add col
    inc r

proc detQ(a0: seq[seq[Q]]): Q =
  var a = a0
  let n = a.len
  result = qone()
  for i in 0 ..< n:
    var p = -1
    for k in i ..< n:
      if not a[k][i].isZero:
        p = k
        break
    if p < 0: return qzero()
    if p != i:
      swap(a[p], a[i])
      result = -result
    result = result * a[i][i]
    for k in i + 1 ..< n:
      if not a[k][i].isZero:
        let f = a[k][i] / a[i][i]
        for j in i ..< n: a[k][j] = a[k][j] - f * a[i][j]

proc inverseQ(a0: seq[seq[Q]]; context: string): seq[seq[Q]] =
  let n = a0.len
  var aug = newSeq[seq[Q]](n)
  for i in 0 ..< n:
    aug[i] = a0[i]
    for j in 0 ..< n: aug[i].add(if i == j: qone() else: qzero())
  let piv = rrefQ(aug)
  if piv.len < n or piv[^1] >= n:
    fail("The matrix is singular (its determinant is 0), so it has no inverse" & context & ".")
  for i in 0 ..< n: result.add aug[i][n ..< 2 * n]

proc irootFloor(n: BigInt; p: int): BigInt =
  if n.isZero or p == 1: return n
  var x = toBig(1) shl ((bitLen(n) + p - 1) div p)
  let pm1 = toBig(p - 1)
  let pb = toBig(p)
  while true:
    let y = divmod(x * pm1 + divmod(n, pow(x, p - 1)).q, pb).q
    if cmp(y, x) >= 0: return x
    x = y

proc rootQ(a: Q; p: int): float64 =
  if a.isZero: return 0.0
  let t = bitLen(a.n) - bitLen(a.d)
  let k = 66 - floorDiv(t, p)
  let s = k * p
  let (num, den) = if s >= 0: (a.n shl s, a.d) else: (a.n, a.d shl (-s))
  let q = irootFloor(divmod(num, den).q, p)
  let exact = pow(q, p) * den == num
  toFloatScaled((q shl 1) + toBig(if exact: 0 else: 1), -k - 1)

proc wholeExponent(v: Value): int64 =
  let what = "A power of a matrix"
  let x = numOf(v)
  if x.kind == vkInt:
    if x.isBig: fail(what & ": the exponent " & $x & " is too large.")
    return x.i
  if x.f != x.f or abs(x.f) == Inf or x.f != trunc(x.f):
    fail(what & " needs a whole exponent; got " & fmtFloat(x.f) & ".")
  if abs(x.f) > 9.0e18: fail(what & ": the exponent " & fmtFloat(x.f) & " is too large.")
  int64(x.f)

proc matPowExact(a: Value; e: int64): Value =
  let what = "A power of a matrix"
  let rows = rowsOf(a, what)
  let n = rows.len
  if rows[0].len != n:
    fail(what & " needs a square matrix; got " & listText(a) & ".")
  if e == 0: return intIdentity(n)
  if e == 1: return a
  if e == int64.low: fail(what & ": the exponent " & $e & " is too large.")
  let q = finiteEntries(rows, what)
  qWhat = what
  var base = q
  var allInt = allIntRows(rows)
  if e < 0:
    base = inverseQ(q, if e == -1: "" else: " (A^{" & $e & "} is a power of the inverse)")
    allInt = false
  var k = if e < 0: -e else: e
  proc mulQ(x, y: seq[seq[Q]]): seq[seq[Q]] =
    result = newSeq[seq[Q]](n)
    for i in 0 ..< n:
      result[i] = newSeq[Q](n)
      for j in 0 ..< n:
        var s = qzero()
        for t in 0 ..< n: s = s + x[i][t] * y[t][j]
        result[i][j] = s
  var res: seq[seq[Q]]
  var have = false
  var sq = base
  while k > 0:
    if (k and 1) == 1:
      res = if have: mulQ(res, sq) else: sq
      have = true
    k = k shr 1
    if k > 0: sq = mulQ(sq, sq)
  var outr = newMat(n, n)
  for i in 0 ..< n:
    for j in 0 ..< n: outr[i][j] = qValue(res[i][j], allInt)
  rowsValue(outr)

proc elementwise(op: BinOp; opText: string; l, r: Value): Value =
  if l.isList and r.isList:
    if l.items.len != r.items.len:
      fail("Element-wise " & opText & " needs lists of the same length; got " & $l.items.len &
           " and " & $r.items.len & " elements.")
    var res = newSeq[Value](l.items.len)
    proc one(k: int) = res[k] = elementwise(op, opText, l.items[k], r.items[k])
    if compiledMode and threadBudget > 1 and l.items.len >= parListLen:
      for k in parallelIndexed(l.items.len, one): one(k)
    else:
      for k in 0 ..< l.items.len: one(k)
    return newList(res)
  arith(op, l, r)

proc scaleList(v: Value; s: Value; left: bool): Value =
  if v.isList:
    var res = newSeq[Value](v.items.len)
    proc one(k: int) = res[k] = scaleList(v.items[k], s, left)
    if compiledMode and threadBudget > 1 and v.items.len >= parListLen:
      for k in parallelIndexed(v.items.len, one): one(k)
    else:
      for k in 0 ..< v.items.len: one(k)
    return newList(res)
  if left: arith(boMul, s, v) else: arith(boMul, v, s)

proc pairEntries(a, b: Value; what: string; terms: var seq[tuple[a, b: Value]]) =
  if a.isList and b.isList:
    if a.items.len != b.items.len:
      fail(what & " needs the same number of entries on both sides; got " & $a.items.len &
           " and " & $b.items.len & ".")
    for k in 0 ..< a.items.len: pairEntries(a.items[k], b.items[k], what, terms)
  elif a.isList or b.isList:
    fail(what & " needs lists of the same shape; one has a list where the other has " &
         kindText(if a.isList: b else: a) & ".")
  else: terms.add (a, b)

proc dotProduct(a, b: Value; what: string): Value =
  var terms: seq[tuple[a, b: Value]]
  pairEntries(a, b, what, terms)
  exactSum(terms, what)

proc deepEntries(v: Value; into: var seq[Value]) =
  if v.isList:
    for x in v.items: deepEntries(x, into)
  else: into.add v

proc vectorOf(v: Value; what: string): seq[Value] =
  if not v.isList: fail(what & " needs a vector (a list); got " & kindText(v) & ".")
  if not v.isListOfLists:
    for x in v.items:
      if x.isList:
        fail(what & " needs a vector: a list of numbers (or a matrix of one row or one column).")
    return v.items
  let rows = rowsOf(v, what)
  if rows.len == 1: return rows[0]
  if rows[0].len == 1:
    for r in rows: result.add r[0]
    return
  fail(what & " needs a vector; " & listText(v) & " is a matrix of more than one row and column.")

proc crossProduct(a, b: Value; what: string): Value =
  let (u, v) = (vectorOf(a, what), vectorOf(b, what))
  if u.len != 3 or v.len != 3:
    fail(what & " is of two 3-vectors; got " & $u.len & " and " & $v.len & " entries.")
  proc comp(i, j: int): Value =
    exactSum(@[(u[i], v[j]), (negate(u[j]), v[i])], what)
  newList(@[comp(1, 2), comp(2, 0), comp(0, 1)])

proc matBin(op: BinOp; opText: string; left, right: Value): Value =
  let ll = left.isList
  let rl = right.isList
  case op
  of boAdd, boSub:
    if ll and rl: return elementwise(op, opText, left, right)
    nil
  of boMul:
    if ll and rl:
      if left.isListOfLists and right.isListOfLists:
        let what = "A product of matrices"
        let (a, b) = (rowsOf(left, what), rowsOf(right, what))
        if a[0].len != b.len:
          fail(what & " needs as many entries in each row on the left as rows on the right; got " &
               listText(left) & " times " & listText(right) & ".")
        var outr = newMat(a.len, b[0].len)
        proc row(i: int) =
          for j in 0 ..< b[0].len:
            var terms = newSeqOfCap[tuple[a, b: Value]](b.len)
            for k in 0 ..< b.len: terms.add (a[i][k], b[k][j])
            outr[i][j] = exactSum(terms, what)
        if compiledMode and threadBudget > 1 and a.len >= 2 and a.len * b[0].len * b.len >= parMatWork:
          for i in parallelIndexed(a.len, row): row(i)
        else:
          for i in 0 ..< a.len: row(i)
        return rowsValue(outr)
      if left.isListOfLists:
        let what = "A matrix times a list"
        let a = rowsOf(left, what)
        if a[0].len != right.items.len:
          fail(what & " (a column) needs as many entries in the list as in each row of the " &
               "matrix; got " & listText(left) & " times " & listText(right) & ".")
        var res: seq[Value]
        for i in 0 ..< a.len:
          var terms = newSeqOfCap[tuple[a, b: Value]](a[i].len)
          for k in 0 ..< a[i].len: terms.add (a[i][k], right.items[k])
          res.add exactSum(terms, what)
        return newList(res)
      if right.isListOfLists:
        let what = "A list times a matrix"
        let b = rowsOf(right, what)
        if left.items.len != b.len:
          fail(what & " (a row) needs as many entries in the list as the matrix has rows; got " &
               listText(left) & " times " & listText(right) & ".")
        var res: seq[Value]
        for j in 0 ..< b[0].len:
          var terms = newSeqOfCap[tuple[a, b: Value]](b.len)
          for k in 0 ..< b.len: terms.add (left.items[k], b[k][j])
          res.add exactSum(terms, what)
        return newList(res)
      fail((if opText == "*": "\\cdot" else: opText) & " of two lists: a list has no side of its own, so there is no matrix " &
           "product to take; got " & listText(left) & " and " & listText(right) & ". For the sum " &
           "of the products write \\boxdot, for entry by entry \\odot; for a matrix of one row write " &
           "\\begin{pmatrix} 1 & 2 & 3 \\end{pmatrix}, of one column \\begin{pmatrix} 1 \\\\ 2 \\\\ 3 \\end{pmatrix}.")
    if left.isNumeric and rl: return scaleList(right, left, true)
    if ll and right.isNumeric: return scaleList(left, right, false)
    nil
  of boDiv, boMod, boCup, boCap, boUplus, boSetminus, boSqcap: nil
  of boPow:
    if left.isListOfLists: return matPowExact(left, wholeExponent(right))
    nil
  of boOdot:
    if ll and rl: return elementwise(boMul, "\\odot", left, right)
    if ll or rl:
      fail("\\odot multiplies two lists of the same shape, element by element, or two numbers; got " &
           listText(left) & " and " & listText(right) & ".")
    nil
  of boOtimes:
    if ll and rl:
      let what = "\\otimes"
      if not left.isListOfLists and not right.isListOfLists:
        var res: seq[Value]
        for x in vectorOf(left, what):
          for y in vectorOf(right, what): res.add arith(boMul, x, y)
        return newList(res)
      if not left.isListOfLists or not right.isListOfLists:
        fail(what & " of a matrix and a list: a list of numbers has no side of its own here; write " &
             "it as a matrix of one row, \\begin{pmatrix} 1 & 2 & 3 \\end{pmatrix}, or of one column, " &
             "\\begin{pmatrix} 1 \\\\ 2 \\\\ 3 \\end{pmatrix}.")
      let (a, b) = (rowsOf(left, what), rowsOf(right, what))
      var outr: seq[seq[Value]]
      for i in 0 ..< a.len:
        for k in 0 ..< b.len:
          var row: seq[Value]
          for x in a[i]:
            for y in b[k]: row.add arith(boMul, x, y)
          outr.add row
      return rowsValue(outr)
    if ll or rl:
      fail("\\otimes is of two lists (their Kronecker product) or two numbers; got " &
           listText(left) & " and " & listText(right) & ".")
    nil
  of boBoxdot:
    if ll and rl: return dotProduct(left, right, "The dot product (\\boxdot)")
    if ll or rl:
      fail("The dot product (\\boxdot) is of two lists; got " & listText(left) & " and " &
           listText(right) & ".")
    nil
  of boCross:
    if ll and rl: return crossProduct(left, right, "The cross product (\\bold{\\times})")
    if ll or rl:
      fail("The cross product (\\bold{\\times}) is of two 3-vectors; got " & listText(left) &
           " and " & listText(right) & ".")
    nil

proc normOf(v: Value; label: string; order: Value): Value =
  var p = 2'i64
  var realP = 0.0
  if label.len > 0:
    case label
    of "F", "f", "fro", "Fro", "frob", "Frob", "L2", "l2": p = 2
    of "L1", "l1": p = 1
    of "L\\infty": p = 0
    else:
      fail("\\lVert .. \\rVert_{\\mathrm{" & label & "}}: the norms written with \\mathrm are " &
           "F (Frobenius), L1, L2 and L\\infty; or write a number p > 0, or \\infty.")
  elif order != nil:
    let o = numOf(order)
    if o.kind == vkFloat and o.f == Inf: p = 0
    elif o.kind == vkInt and not o.isBig and o.i >= 1: p = o.i
    elif o.kind == vkFloat and o.f >= 1.0 and o.f == trunc(o.f) and o.f < 1.0e9: p = int64(o.f)
    elif finiteNum(o) and cmpNum(o, newInt(0)) > 0:
      p = -1
      realP = fOf(o)
    else:
      fail("\\lVert .. \\rVert_{p} needs p > 0 (or \\infty); got " & $o & ".")
  if p > 1_000_000: fail("\\lVert .. \\rVert_{" & $p & "}: the order is too large.")
  if not v.isList: fail(normTakes & kindText(v) & normList)
  var xs: seq[Value]
  deepEntries(v, xs)
  var allInt = true
  var anyInf = false
  for x in xs:
    let n = numOf(x)
    if n.kind != vkInt: allInt = false
    if not finiteNum(n): anyInf = true
  if p == 0:
    var best = newInt(0)
    for x in xs:
      let a = absolute(x)
      if cmpNum(a, best) > 0: best = a
    return (if allInt or best.kind == vkFloat: best else: newFloat(fOf(best)))
  if anyInf: return newFloat(Inf)
  qWhat = "a norm"
  if p == -1:
    var s = qzero()
    for x in xs: s = s + qOf(newFloat(fpow(abs(fOf(x)), realP)))
    return newFloat(fpow(qFloat(s).f, 1.0 / realP))
  var s = qzero()
  for x in xs:
    let a = absQ(qOf(x))
    var t = qone()
    for _ in 1 .. p: t = t * a
    s = s + t
  if p == 1: return qValue(s, allInt)
  newFloat(rootQ(s, int(p)))

proc identityMatrix(nv: Value): Value =
  let x = numOf(nv)
  let ok = (x.kind == vkInt and not x.isBig and x.i >= 1 and x.i <= 10000) or
           (x.kind == vkFloat and x.f >= 1.0 and x.f <= 10000.0 and x.f == trunc(x.f))
  if not ok:
    fail("\\mathbb{I}_{n} is the n by n identity matrix, n a whole number from 1 to 10000; got " &
         $x & ".")
  intIdentity(int(fOf(x)))

proc transposeOf(v: Value): Value =
  let what = "The transpose"
  if not v.isListOfLists:
    fail(what & " is of a list of lists, all of one length; got " & listText(v) & ".")
  rowsValue(transposed(rowsOf(v, what)))

proc linalgBuiltin(name: string; args: seq[Value]; base: Value; handled: var bool): Value =
  handled = true
  proc square(v: Value): seq[seq[Value]] =
    result = rowsOf(v, name)
    if result[0].len != result.len:
      fail(name & " needs a square matrix; got " & listText(v) & ".")
  case name
  of "\\det":
    let rows = square(args[0])
    qValue(detQ(finiteEntries(rows, name)), allIntRows(rows))
  of "\\operatorname{dim}", "\\dim":
    let a = args[0]
    if a.isListOfLists:
      let rows = rowsOf(a, name)
      return newList(@[newInt(int64(rows.len)), newInt(int64(rows[0].len))])
    if a.isList: return newList(@[newInt(int64(a.items.len))])
    fail(name & " is of a list; got " & kindText(a) & ".")
  of "\\operatorname{transpose}":
    transposeOf(args[0])
  of "\\operatorname{inv}":
    let rows = square(args[0])
    floatRows(inverseQ(finiteEntries(rows, name), ""))
  of "\\operatorname{rref}":
    var rows = finiteEntries(rowsOf(args[0], name), name)
    discard rrefQ(rows)
    floatRows(rows)
  of "\\operatorname{rank}":
    let rows = if args.len == 1: rowsOf(args[0], name)
               else: rowsOf(newList(args), name)
    var q = finiteEntries(rows, name)
    newInt(int64(rrefQ(q).len))
  of "\\ker", "\\operatorname{ker}", "\\operatorname{null}", "\\operatorname{nullspace}":
    var rows = finiteEntries(rowsOf(args[0], name), name)
    let n = rows[0].len
    let piv = rrefQ(rows)
    var basis: seq[Value]
    for fc in 0 ..< n:
      if fc in piv: continue
      var x = newSeq[Value](n)
      for i in 0 ..< n: x[i] = newFloat(0.0)
      x[fc] = newFloat(1.0)
      for pi, pc in piv: x[pc] = qFloat(-rows[pi][fc])
      basis.add newList(x)
    newList(basis)
  of "\\operatorname{im}", "\\operatorname{col}", "\\operatorname{image}", "\\operatorname{colspace}":
    let rows0 = rowsOf(args[0], name)
    var rows = finiteEntries(rows0, name)
    var res: seq[Value]
    for pc in rrefQ(rows):
      var col: seq[Value]
      for r in rows0: col.add r[pc]
      res.add newList(col)
    newList(res)
  of "\\operatorname{solve}":
    var A: seq[seq[Value]]
    var b: seq[Value]
    if args.len == 2:
      A = rowsOf(args[0], name)
      if not args[1].isList or args[1].isListOfLists:
        fail(name & "(A, b) needs the list b; got " & listText(args[1]) & ".")
      b = args[1].items
      if b.len != A.len:
        fail(name & "(A, b): b has " & $b.len & " entries, but A has " & plural(A.len, "row") & ".")
    else:
      let rows = rowsOf(args[0], name)
      if rows[0].len < 2:
        fail(name & " with one argument needs the augmented matrix (A | b), of at least 2 columns.")
      for r in rows:
        A.add r[0 ..< r.len - 1]
        b.add r[^1]
    let n = A[0].len
    var aug = finiteEntries(A, name)
    for i in 0 ..< aug.len:
      if not finiteNum(b[i]): fail(name & " needs finite numbers; b has " & $numOf(b[i]) & ".")
      aug[i].add qOf(b[i])
    let piv = rrefQ(aug)
    if piv.len > 0 and piv[^1] == n:
      fail("The linear system has no solution (its equations contradict each other).")
    if piv.len < n:
      fail("The linear system has infinitely many solutions (" & $(n - piv.len) & " of its " & $n &
           " unknowns are free), so it has no single solution.")
    var x: seq[Value]
    for i in 0 ..< n: x.add qFloat(aug[i][n])
    newList(x)
  of "\\operatorname{proj}":
    if base.isNil:
      fail(name & " is written \\operatorname{proj}_{U}(v): the projection of v onto U " &
           "(a vector, or a matrix for its column space).")
    let v = finiteEntries(@[vectorOf(args[0], name)], name)[0]
    var basis: seq[seq[Q]]
    if base.isListOfLists: basis = finiteEntries(transposed(rowsOf(base, name)), name)
    elif base.isList: basis = finiteEntries(@[vectorOf(base, name)], name)
    else:
      fail("\\operatorname{proj}_{U}(v): U must be a vector or a matrix; got " & listText(base) & ".")
    for bv in basis:
      if bv.len != v.len:
        fail("\\operatorname{proj}_{U}(v): U's vectors have " & $bv.len & " entries but v has " &
             $v.len & ".")
    proc dotQ(x, y: seq[Q]): Q =
      result = qzero()
      for k in 0 ..< x.len: result = result + x[k] * y[k]
    var ortho: seq[seq[Q]]
    for bi in basis:
      var u = bi
      for o in ortho:
        let c = dotQ(u, o) / dotQ(o, o)
        for k in 0 ..< u.len: u[k] = u[k] - c * o[k]
      if not dotQ(u, u).isZero: ortho.add u
    var p = newSeq[Q](v.len)
    for k in 0 ..< v.len: p[k] = qzero()
    for o in ortho:
      let c = dotQ(v, o) / dotQ(o, o)
      for k in 0 ..< v.len: p[k] = p[k] + c * o[k]
    var res: seq[Value]
    for x in p: res.add qFloat(x)
    newList(res)
  of "\\operatorname{cross}":
    crossProduct(args[0], args[1], name)
  of "\\operatorname{line}":
    newList(@[newList(vectorOf(args[0], name)), newList(vectorOf(args[1], name))])
  of "\\operatorname{plane}":
    if args.len == 2:
      return newList(@[newList(vectorOf(args[0], name)), newList(vectorOf(args[1], name))])
    newList(@[newList(vectorOf(args[0], name)), crossProduct(args[1], args[2], name),
              newList(vectorOf(args[1], name)), newList(vectorOf(args[2], name))])
  of "\\operatorname{diag}":
    let a = args[0]
    if a.isListOfLists:
      let rows = rowsOf(a, name)
      var d: seq[Value]
      for i in 0 ..< min(rows.len, rows[0].len): d.add rows[i][i]
      return newList(d)
    if a.isList:
      let v = a.items
      var rows = newMat(v.len, v.len)
      for i in 0 ..< v.len:
        for j in 0 ..< v.len: rows[i][j] = (if i == j: v[i] else: newInt(0))
      return rowsValue(rows)
    fail(name & " is of a list (the diagonal matrix it makes) or a matrix (its diagonal); got " &
         kindText(a) & ".")
  of "\\operatorname{trace}", "\\operatorname{tr}":
    let rows = square(args[0])
    var terms: seq[tuple[a, b: Value]]
    for i in 0 ..< rows.len: terms.add (rows[i][i], newInt(1).Value)
    exactSum(terms, name)
  else:
    handled = false
    nil
