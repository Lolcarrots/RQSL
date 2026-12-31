proc lxZero(x: Lx): bool = x.kind == lxConst and x.c.isZero
proc lxOne(x: Lx): bool = x.kind == lxConst and x.c.isOne
proc lxN(k: int64): Lx = lxC(cInt(k))

proc dAdd(a, b: Lx): Lx =
  if lxZero(a): b elif lxZero(b): a else: lx2(lxAdd, a, b)

proc dNeg(a: Lx): Lx =
  if lxZero(a): a
  elif a.kind == lxNeg: a.k[0]
  else: Lx(kind: lxNeg, k: @[a])

proc dSub(a, b: Lx): Lx =
  if lxZero(b): a elif lxZero(a): dNeg(b) else: lx2(lxSub, a, b)

proc dMul(a, b: Lx): Lx =
  if lxZero(a) or lxZero(b): lxN(0)
  elif lxOne(a): b
  elif lxOne(b): a
  else: lx2(lxMul, a, b)

proc dDiv(a, b: Lx): Lx =
  if lxZero(a): lxN(0)
  elif lxOne(b): a
  else: lx2(lxDiv, a, b)

proc hasVar(x: Lx): bool =
  if x.isNil: return false
  if x.kind == lxVar: return true
  for k in x.k:
    if hasVar(k): return true
  for c in x.conds:
    if hasVar(c.l) or hasVar(c.r): return true
  false

proc dLx(x: Lx; vi: int): Lx =
  template d(i: int): Lx = dLx(x.k[i], vi)
  case x.kind
  of lxVar: (if x.vi == vi: lxN(1) else: lxN(0))
  of lxConst: lxN(0)
  of lxAdd: dAdd(d(0), d(1))
  of lxSub: dSub(d(0), d(1))
  of lxNeg: dNeg(d(0))
  of lxMul: dAdd(dMul(d(0), x.k[1]), dMul(x.k[0], d(1)))
  of lxDiv:
    let (u, v) = (x.k[0], x.k[1])
    let (du, dv) = (d(0), d(1))
    if lxZero(dv): return dDiv(du, v)
    dDiv(dSub(dMul(du, v), dMul(u, dv)), lx2(lxMul, v, v))
  of lxPow:
    let (u, w) = (x.k[0], x.k[1])
    let du = d(0)
    if not hasVar(w):
      if lxZero(du): return lxN(0)
      let c1 = if w.kind == lxConst: lxC(cSub(w.c, cOne())) else: lx2(lxSub, w, lxN(1))
      let p = if c1.kind == lxConst and c1.c.isOne: u else: lx2(lxPow, u, c1)
      return dMul(dMul(w, p), du)
    let dw = d(1)
    dMul(x, dAdd(dMul(dw, lxFnOf("ln", u)), dDiv(dMul(w, du), u)))
  of lxRoot:
    let du = d(0)
    if lxZero(du): return lxN(0)
    let n = x.rootN
    let den = if n == 2: dMul(lxN(2), x) else: dMul(lxN(n), lx2(lxPow, x, lxN(n - 1)))
    dDiv(du, den)
  of lxAbs: dDiv(dMul(d(0), x.k[0]), x)
  of lxFloor, lxCeil, lxRound: lxN(0)
  of lxMin, lxMax:
    let (a, b) = (x.k[0], x.k[1])
    Lx(kind: lxCases, k: @[d(0), d(1)],
       conds: @[Lc(kind: lcRel, rop: (if x.kind == lxMin: roLe else: roGe), l: a, r: b)])
  of lxFact, lxBinom:
    lx2(lxMul, lxN(0), x)
  of lxMod:
    dSub(d(0), dMul(d(1), Lx(kind: lxFloor, k: @[lx2(lxDiv, x.k[0], x.k[1])])))
  of lxCases:
    var r = Lx(kind: lxCases, conds: x.conds)
    for i in 0 ..< x.k.len: r.k.add d(i)
    r
  of lxNone: x
  of lxFn:
    let u = x.k[0]
    let du = d(0)
    if lxZero(du): return lxN(0)
    proc sq(a: Lx): Lx = lx2(lxMul, a, a)
    case x.fn
    of "sin": dMul(lxFnOf("cos", u), du)
    of "cos": dNeg(dMul(lxFnOf("sin", u), du))
    of "tan": dMul(lx2(lxAdd, lxN(1), sq(x)), du)
    of "cot": dNeg(dMul(lx2(lxAdd, lxN(1), sq(x)), du))
    of "sec": dMul(dMul(x, lxFnOf("tan", u)), du)
    of "csc": dNeg(dMul(dMul(x, lxFnOf("cot", u)), du))
    of "asin", "acos":
      let r = dDiv(du, Lx(kind: lxRoot, rootN: 2, k: @[lx2(lxSub, lxN(1), sq(u))]))
      if x.fn == "asin": r else: dNeg(r)
    of "atan": dDiv(du, lx2(lxAdd, lxN(1), sq(u)))
    of "sinh": dMul(lxFnOf("cosh", u), du)
    of "cosh": dMul(lxFnOf("sinh", u), du)
    of "tanh": dMul(lx2(lxSub, lxN(1), sq(x)), du)
    of "exp": dMul(x, du)
    of "ln": dDiv(du, u)
    else: cannotWorkOut("the derivative of the function " & x.fn)

proc lxAt(x: Lx; a: seq[Cst]): Lx =
  if x.isNil: return nil
  case x.kind
  of lxVar: lxC(a[x.vi - 1])
  of lxConst: x
  else:
    var r = Lx(kind: x.kind, vi: x.vi, c: x.c, fn: x.fn, rootN: x.rootN)
    for k in x.k: r.k.add lxAt(k, a)
    for c in x.conds:
      r.conds.add Lc(kind: c.kind, rop: c.rop, l: lxAt(c.l, a), r: lxAt(c.r, a), a: c.a, b: c.b, truth: c.truth)
    r

proc lcAt(c: Lc; a: seq[Cst]): Lc =
  if c.isNil: return nil
  Lc(kind: c.kind, rop: c.rop, l: lxAt(c.l, a), r: lxAt(c.r, a), a: lcAt(c.a, a),
     b: lcAt(c.b, a), truth: c.truth)

proc lxAtFull(x: Lx; a: seq[Cst]): Lx =
  if x.isNil: return nil
  case x.kind
  of lxVar: lxC(a[x.vi - 1])
  of lxConst: x
  else:
    var r = Lx(kind: x.kind, vi: x.vi, c: x.c, fn: x.fn, rootN: x.rootN)
    for k in x.k: r.k.add lxAtFull(k, a)
    for c in x.conds: r.conds.add lcAt(c, a)
    r

type
  DerivError = object of CatchableError

proc noDeriv(msg: string) {.noreturn.} =
  raise newException(DerivError, msg)

proc showC(c: Cst): string = $newFloat(cToFloat(c))

proc sideParts(s: Ser): tuple[c0, c1: Cst] =
  let one = scOne()
  let tee = scT(cOne())
  var c0 = cZero()
  var c1 = cZero()
  for term in s.t:
    let osc = not term.osc.isNil
    let r0 = scCmp(term.s, one)
    if r0 > 0:
      if osc: noDeriv("near the point it keeps oscillating ever more widely")
      noDeriv("near the point it goes to " & (if cSign(term.c) > 0: "inf" else: "-inf"))
    if r0 == 0:
      if osc: noDeriv("near the point it keeps oscillating")
      c0 = term.c
      continue
    let r1 = scCmp(term.s, tee)
    if r1 > 0:
      if osc: noDeriv("near the point its slope keeps oscillating")
      noDeriv("its slope there is infinite")
    if r1 == 0:
      if osc: noDeriv("near the point its slope keeps oscillating")
      c1 = term.c
      continue
    break
  if s.hasErr and scCmp(s.err, tee) >= 0: needMore()
  (c0, c1)

proc lineVars(a: seq[Cst]; i, side: int): seq[Ser] =
  for k, c in a:
    if k == i:
      let t = sMono(cInt(side), scT(cOne()))
      result.add (if c.isZero: t else: Ser(t: @[STerm(c: c, s: scOne())] & t.t))
    else:
      result.add sConst(c)

proc slopeAt(x: Lx; a: seq[Cst]; i: int; at: Cst): Cst =
  var parts: array[2, tuple[c0, c1: Cst]]
  for j, side in [1, -1]:
    var done = false
    for n in limitDepths:
      let st = LimState(ctx: SCtx(n: n), vars: lineVars(a, i, side))
      try:
        parts[j] = sideParts(lxSer(x, st))
        done = true
        break
      except NeedMore:
        discard
      except LimDomain as e:
        noDeriv("it is not defined " & (if side > 0: "just above" else: "just below") &
                " the point: there is " & e.msg)
    if not done:
      undecided("its series did not settle with " & $limitDepths[^1] & " terms")
  for j, side in [1, -1]:
    if not cEq(parts[j].c0, at):
      noDeriv("it is not continuous there: its value is " & showC(at) & ", and " &
              (if side > 0: "from above" else: "from below") & " it goes to " & showC(parts[j].c0))
  let (r, l) = (parts[0].c1, cNeg(parts[1].c1))
  if not cEq(r, l):
    noDeriv("its slope from above is " & showC(r) & " and from below " & showC(l))
  r

type
  DTree = ref object
    isLeaf: bool
    outK: int
    along: seq[int]
    items: seq[DTree]

proc dMap(t: DTree; f: proc (l: DTree): DTree): DTree =
  if t.isLeaf: return f(t)
  result = DTree()
  for it in t.items: result.items.add dMap(it, f)

proc derivName(name: string): tuple[base: string, order: int] =
  var b = name
  var k = 0
  while b.len > 0 and b[^1] == '\'':
    inc k
    b.setLen(b.len - 1)
  (b, k)

proc derivative(rt: Runtime; n: Node; sc: Scope; args: seq[Value]; op = doPrime;
                opText = ""; along: seq[string] = @[]): Value =
  let (base, order0) = derivName(n.fname)
  let order = case op
              of doPrime: order0
              of doGrad, doDiv, doCurl: 1
              of doLap: 2
  if traceOn and rt.hasFunc(base): traceRead("call", base)
  beginExact()
  defer: endExact()
  let what = if op == doPrime: writtenOf(n) else: opText
  if n.power != nil:
    fail("A power written on " & base & " may be read two ways: write (" & writtenOf(n) & ")^{..}.")
  var point: seq[Cst]
  proc inputTree(v: Value; who: string): LxTree =
    let x = v
    case x.kind
    of vkInt, vkFloat:
      point.add valueCst(x, what)
      LxTree(leaf: Lx(kind: lxVar, vi: point.len))
    of vkList:
      var t = LxTree()
      for e in x.items: t.items.add inputTree(e, who)
      t
    else:
      fail("A derivative takes numbers, or lists of them; " & who & " is " & kindText(x) & ": " &
           what & ".")
  var body: Node
  var bodyScope = rt.globals
  var outTree: DTree
  var outs: seq[Lx]
  var env = LimEnv()
  let fn = rt.funcOf(base)
  var alongInputs: seq[int]
  if fn != nil:
    var inputsOf = initTable[string, seq[int]]()
    for k, p in fn.params:
      let ty = if k < fn.paramTypes.len: fn.paramTypes[k] else: ""
      let v = settle(args[k], ty, "Parameter " & p & " of " & base)
      let lo = point.len
      let t = inputTree(v, "parameter " & p)
      if t.leaf != nil: env.names[p] = t.leaf else: env.lists[p] = t
      var ins: seq[int]
      for i in lo ..< point.len: ins.add i
      inputsOf[p] = ins
    for k, a in along:
      if a notin inputsOf:
        fail(what & ": " & a & " is not a parameter of " & base & " (its parameters: " &
             fn.params.join(", ") & "): the subscript of \\nabla names the parameters the " &
             "gradient is along.")
      if a in along[0 ..< k]:
        fail(what & ": the subscript of \\nabla names " & a & " twice.")
      alongInputs.add inputsOf[a]
    body = fn.body
  elif along.len > 0:
    fail(what & ": the subscript of \\nabla names parameters of the function, and " & base &
         (if base in builtinNames: " is a built-in, whose parameters have no names: write \\nabla " &
                                    writtenOf(n) & " (along every input)"
          else: " is not a function the program defines") & ".")
  else:
    var call = Node(kind: nCall, fname: base, base: n.base)
    for k, a in args:
      let t = inputTree(a, "argument " & $(k + 1))
      if t.leaf.isNil: cannotWorkOut("the derivative of " & base & " of a list")
      let nm = "\x1dd" & $k
      env.names[nm] = t.leaf
      call.kids.add Node(kind: nSym, sym: nm)
    body = call
    bodyScope = sc
  proc outputs(b: Node): DTree =
    var e = b
    while e != nil and e.kind == nParens: e = e.kids[0]
    if e != nil and e.kind == nTuple:
      result = DTree()
      for k in e.kids: result.items.add outputs(k)
      return
    if e != nil and e.kind in {nRel, nLogic, nNot, nBigLogic}:
      fail(what & ": a derivative is of a function that gives numbers, or lists of them, and " &
           base & " gives a truth value, " & writtenOf(e) & ".")
    let lx = toLx(rt, e, bodyScope, env)
    outs.add lx
    DTree(isLeaf: true, outK: outs.len - 1)
  try:
    outTree = outputs(body)
  except Unsupported as e:
    var msg = e.msg.replace("inside a limit's body", "inside " & base & "'s body").replace(
      "in a limit's body", "in " & base & "'s body").replace(
      "in a limit", "in a derivative").replace("a limit of ", "a derivative of ")
    for k, a in n.kids: msg = msg.replace("\x1dd" & $k, writtenOf(a))
    reraise(e, what & ": " & msg)
  except RtError as e:
    if e.msg.startsWith("Cannot use ") and e.msg.endsWith(" as a number"):
      fail(what & ": a derivative is of a function that gives numbers, or lists of them, and " &
           base & " gives " & e.msg["Cannot use ".len ..< e.msg.len - " as a number".len] & ".")
    raise
  let m = point.len
  let scalarIn = args.len == 1 and args[0].kind in {vkInt, vkFloat}
  var tree = outTree
  for _ in 1 .. order:
    tree = dMap(tree, proc (l: DTree): DTree =
      if scalarIn: return DTree(isLeaf: true, outK: l.outK, along: @[0] & l.along)
      result = DTree()
      for i in 0 ..< m: result.items.add DTree(isLeaf: true, outK: l.outK, along: @[i] & l.along))
  var memo = initTable[string, Cst]()
  var exprs = initTable[string, Lx]()
  proc key(k: int; along: seq[int]): string = $k & ":" & along.join(",")
  proc exprOf(k: int; along: seq[int]): Lx =
    let kk = key(k, along)
    if kk in exprs: return exprs[kk]
    result = if along.len == 0: outs[k] else: dLx(exprOf(k, along[1 .. ^1]), along[0] + 1)
    exprs[kk] = result
  proc valueOf(k: int; along: seq[int]): Cst =
    let kk = key(k, along)
    if kk in memo: return memo[kk]
    if along.len == 0:
      try:
        result = cstOf(lxAtFull(outs[k], point), what)
      except RtError as e:
        noDeriv("no value at the point: " & e.msg[0 ..< e.msg.high])
    else:
      let at = valueOf(k, along[1 .. ^1])
      let i = along[0]
      try:
        result = slopeAt(exprOf(k, along[1 .. ^1]), point, i, at)
      except DerivError as e:
        let which = if m == 1: "" else: " along input " & $(i + 1)
        let orderText = if along.len == 1: "" else: " of order " & $along.len
        noDeriv("no derivative" & orderText & which & ": " & e.msg)
    memo[kk] = result
  let savedWork = (workDone, workBudget)
  defer:
    workDone = savedWork[0]
    workBudget = savedWork[1]
  proc build(t: DTree): Value =
    if t.isLeaf:
      workDone = 0
      workBudget = 300_000
      return newFloat(cToFloat(valueOf(t.outK, t.along)))
    var items: seq[Value]
    for it in t.items: items.add build(it)
    newList(items)
  proc vecOps(): Value =
    let outLeaves = if outTree.isLeaf: @[outTree] else: (block:
      var ls: seq[DTree]
      for it in outTree.items:
        if not it.isLeaf:
          fail(what & ": " & base & " gives a list of lists; it takes a function that gives " &
               (if op in {doGrad, doLap}: "one number" else: "a list of numbers") & ".")
        ls.add it
      ls)
    proc one(k: int; along: seq[int]): Cst =
      workDone = 0
      workBudget = 300_000
      valueOf(k, along)
    case op
    of doGrad, doLap:
      if not outTree.isLeaf:
        fail(what & ": " & base & " gives a list of " & $outLeaves.len & " numbers; " &
             (if op == doGrad: "the gradient \\nabla is of a function that gives one number (the " &
                               "derivative of one that gives a list, its Jacobian, is " & base & "^{\\prime}(..))"
              else: "the Laplacian \\nabla^{2} is of a function that gives one number") & ".")
      if op == doGrad:
        var items: seq[Value]
        if along.len > 0:
          for i in alongInputs: items.add newFloat(cToFloat(one(0, @[i])))
        else:
          for i in 0 ..< m: items.add newFloat(cToFloat(one(0, @[i])))
        return newList(items)
      var s = cZero()
      for i in 0 ..< m: s = cAdd(s, one(0, @[i, i]))
      return newFloat(cToFloat(s))
    of doDiv:
      if outTree.isLeaf or outLeaves.len != m:
        fail(what & ": the divergence \\nabla \\cdot is of a function that gives as many numbers as " &
             "it takes; " & base & " takes " & $m & " and gives " &
             (if outTree.isLeaf: "one" else: $outLeaves.len) & ".")
      var s = cZero()
      for i in 0 ..< m: s = cAdd(s, one(outLeaves[i].outK, @[i]))
      return newFloat(cToFloat(s))
    of doCurl:
      if m != 3 or outTree.isLeaf or outLeaves.len != 3:
        fail(what & ": the curl \\nabla \\times is of a function that takes three numbers and " &
             "gives three; " & base & " takes " & $m & " and gives " &
             (if outTree.isLeaf: "one" else: $outLeaves.len) & ".")
      let f = [outLeaves[0].outK, outLeaves[1].outK, outLeaves[2].outK]
      let c1 = cSub(one(f[2], @[1]), one(f[1], @[2]))
      let c2 = cSub(one(f[0], @[2]), one(f[2], @[0]))
      let c3 = cSub(one(f[1], @[0]), one(f[0], @[1]))
      return newList(@[newFloat(cToFloat(c1)), newFloat(cToFloat(c2)), newFloat(cToFloat(c3))])
    of doPrime: discard
  try:
    if op != doPrime: return vecOps()
    build(tree)
  except DerivError as e:
    fail(what & ": " & base & " has " & e.msg & ".")
  except LimitUndecided as e:
    fail(what & ": the derivative cannot be decided: " & e.msg & ".")
  except LimNotRead as e:
    cannotWorkOut("in a derivative, " & e.msg)

proc graphLaplacian(g: Value): Value =
  var keys: seq[string]
  var at = initTable[string, int]()
  for e in g.edges:
    for k in [e.src, e.tgt]:
      if k notin at:
        at[k] = keys.len
        keys.add k
  let n = keys.len
  var a = newSeq[seq[Q]](n)
  for i in 0 ..< n: a[i] = newSeq[Q](n)
  for i in 0 ..< n:
    for j in 0 ..< n: a[i][j] = qzero()
  for e in g.edges:
    if e.relOp == notConnected: continue
    let w = qOf(e.weight)
    let (i, j) = (at[e.src], at[e.tgt])
    a[i][j] = a[i][j] + w
    if undirectedOp(e.relOp) and i != j: a[j][i] = a[j][i] + w
  var rows: seq[seq[Value]]
  for i in 0 ..< n:
    var d = qzero()
    for j in 0 ..< n:
      if j != i: d = d + a[i][j]
    var row: seq[Value]
    for j in 0 ..< n:
      row.add(if i == j: qFloat(d) else: qFloat(qzero() - a[i][j]))
    rows.add row
  newMatrix(rows)

proc evalNabla(rt: Runtime; n: Node; sc: Scope): Value =
  let what = writtenOf(n)
  let body = n.kids[0]
  let op = case n.nablaOp
           of "grad": doGrad
           of "div": doDiv
           of "curl": doCurl
           else: doLap
  if body != nil and body.kind == nCall and not body.inParens and
     (rt.hasFunc(body.fname) or body.fname in builtinNames) and
     not (body.fname.len > 0 and body.fname[^1] == '\''):
    var args: seq[Value]
    for k in body.kids: args.add rt.eval(k, sc)
    return rt.derivative(body, sc, args, op, what, n.nablaVars)
  if op == doLap:
    let v = rt.eval(body, sc)
    if v.kind == vkGraph: return graphLaplacian(v)
    fail(what & ": \\nabla^{2} is the Laplacian of a function at a point, written as a call right " &
         "after it (\\nabla^{2} F(1, 2)), or of a graph (\\nabla^{2} GRAPH); " &
         writtenOf(body) & " is " & kindText(v) & ".")
  let sym = case op
            of doGrad: "\\nabla "
            of doDiv: "\\nabla \\cdot "
            else: "\\nabla \\times "
  fail(what & ": " & sym.strip & " is taken of a function at a point, written as a call right " &
       "after it: " & sym & "F(1, 2, 3).")
