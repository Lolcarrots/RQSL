type
  LxKind = enum
    lxVar, lxConst, lxAdd, lxSub, lxMul, lxDiv, lxNeg, lxPow, lxRoot, lxFn,
    lxAbs, lxFloor, lxCeil, lxRound, lxCases, lxMin, lxMax, lxMod, lxFact, lxBinom, lxNone

  Lx = ref object
    kind: LxKind
    vi: int
    c: Cst
    k: seq[Lx]
    fn: string
    rootN: int
    conds: seq[Lc]

  LcKind = enum lcRel, lcAnd, lcOr, lcXor, lcNot, lcConst

  Lc = ref object
    kind: LcKind
    rop: RelOp
    l, r: Lx
    a, b: Lc
    truth: bool

  LxTree = ref object
    leaf: Lx
    items: seq[LxTree]

  LimEnv = object
    v: string
    names: Table[string, Lx]
    lists: Table[string, LxTree]
    depth: int

proc lxC(c: Cst): Lx = Lx(kind: lxConst, c: c)
proc lx2(k: LxKind; a, b: Lx): Lx = Lx(kind: k, k: @[a, b])
proc lxFnOf(fn: string; a: Lx): Lx = Lx(kind: lxFn, fn: fn, k: @[a])

proc writtenOf(n: Node): string =
  if n.isNil: return "?"
  if n.bracketed: return "[" & writtenBare(n) & "]"
  if n.inParens and n.kind notin {nParens, nTuple}: return "(" & writtenBare(n) & ")"
  writtenBare(n)

proc primeText*(name: string): string =
  var b = name
  var k = 0
  while b.len > 0 and b[^1] == '\'':
    inc k
    b.setLen(b.len - 1)
  if k == 0: name else: b & "^{" & "\\prime".repeat(k) & "}"

proc limitHead(n: Node): string =
  "\\lim_{" & n.limVar & " \\to " & writtenOf(n.kids[0]) &
    (if n.side > 0: "^{+}" elif n.side < 0: "^{-}" else: "") &
    (if n.limSet.len > 0: ", " & n.limVar & " \\in \\mathbb{" & n.limSet & "}" else: "") & "}"

proc writtenBare(n: Node): string =
  case n.kind
  of nNum, nSym, nStyled: exprTextBare(n)
  of nParens: "(" & writtenOf(n.kids[0]) & ")"
  of nNeg: "-" & writtenOf(n.kids[0])
  of nFrac: "\\frac{" & writtenOf(n.kids[0]) & "}{" & writtenOf(n.kids[1]) & "}"
  of nSqrt: "\\sqrt{" & writtenOf(n.kids[0]) & "}"
  of nRoot: "\\sqrt[" & writtenOf(n.kids[0]) & "]{" & writtenOf(n.kids[1]) & "}"
  of nAbs: "\\left| " & writtenOf(n.kids[0]) & " \\right|"
  of nBin:
    if n.bop == boPow: writtenOf(n.kids[0]) & "^{" & writtenOf(n.kids[1]) & "}"
    elif n.bop == boCross: writtenOf(n.kids[0]) & " \\bold{\\times} " & writtenOf(n.kids[1])
    else: writtenOf(n.kids[0]) & " " & n.bopText.replace("*", "\\cdot") & " " & writtenOf(n.kids[1])
  of nCall:
    let circ = if n.times != nil: "^{\\circ " & writtenOf(n.times) & "}" else: ""
    if n.fname.startsWith(overListsMark):
      var parts: seq[string]
      for k in n.kids: parts.add writtenOf(k)
      return n.fname[overListsMark.len .. ^1] & circ & "\\llparenthesis " & parts.join(", ") & " \\rrparenthesis"
    if n.times != nil:
      var parts: seq[string]
      for k in n.kids: parts.add writtenOf(k)
      return n.fname & circ & "(" & parts.join(", ") & ")"
    if n.fname.startsWith(usedWithMark) and n.kids.len == 1:
      return n.fname[usedWithMark.len .. ^1] & " \\triangleright " & writtenOf(n.kids[0])
    var parts: seq[string]
    for k in n.kids: parts.add writtenOf(k)
    let baseText = if n.base.isNil: ""
                   elif n.fname == "\\mathcal{G}" and n.base.kind == nStr: "\\texttt{" & n.base.str & "}"
                   else: writtenOf(n.base)
    primeText(n.fname) & (if n.base != nil: "_{" & baseText & "}" else: "") &
      (if n.power != nil: "^{" & writtenOf(n.power) & "}" else: "") & "(" & parts.join(", ") & ")"
  of nLimit:
    limitHead(n) & " " &
      (if n.kids.len > 1 and n.kids[1] != nil: writtenOf(n.kids[1]) else: "")
  of nIntegral:
    let mo = if n.intMethod.len > 0:
               "\\overset{\\texttt{" & n.intMethod & "}" &
               (if n.intOpts != nil: "^{" & writtenOf(n.intOpts) & "}" else: "") & "}{"
             else: ""
    let mc = if n.intMethod.len > 0: "}" else: ""
    if n.intForm == ifRegion:
      let k = if n.intVars.len == 3: "\\iiint" else: "\\iint"
      var ds = ""
      for v in n.intDiffs: ds &= " \\mathrm{d}" & v
      return mo & k & "_{(" & n.intVars.join(", ") & ") \\in " & writtenOf(n.kids[0]) &
        "}" & mc & " " & writtenOf(n.kids[^1]) & ds
    if n.intForm == ifLine:
      let sub = if n.kids.len == 4: "(" & writtenOf(n.kids[0]) & " \\looparrowleft " & writtenOf(n.kids[1]) &
                                    ") \\in " & writtenOf(n.kids[2])
                elif n.kids.len == 3: writtenOf(n.kids[0]) & "}^{" & writtenOf(n.kids[1])
                else: writtenOf(n.kids[0])
      "\\oint_{" & sub & "} " & writtenOf(n.kids[^1]) & " \\mathrm{d}" & n.intVar
    elif n.intBox >= 2:
      var ds: seq[string]
      var inner = n
      for i in 0 ..< n.intBox:
        ds.insert(" \\mathrm{d}" & inner.intVar, 0)
        if i < n.intBox - 1: inner = inner.kids[2]
      mo & (if n.intBox == 3: "\\iiint_{" else: "\\iint_{") & writtenOf(n.kids[0]) & "}^{" & writtenOf(n.kids[1]) &
        "}" & mc & " " & writtenOf(inner.kids[2]) & ds.join("")
    else:
      mo & "\\int" & (if n.kids[0] != nil: "_{" & writtenOf(n.kids[0]) & "}" else: "") &
        (if n.kids[1] != nil: "^{" & writtenOf(n.kids[1]) & "}" else: "") & mc & " " & writtenOf(n.kids[2]) &
        " \\mathrm{d}" & n.intVar
  of nSum, nProd, nBigLogic, nBigFold:
    var h = case n.kind
            of nSum: "\\sum"
            of nProd: "\\prod"
            of nBigFold: foldName(n.foldOp)
            else: (case n.bigLop
                   of loOr: "\\bigvee"
                   of loAnd: "\\bigwedge"
                   of loXor: "\\bigoplus")
    h.add "_{" & n.iterVar & "=" & writtenOf(n.kids[0]) & "}"
    if n.kids[1] != nil: h.add "^{" & writtenOf(n.kids[1]) & "}"
    h & " " & (if n.kids[^1] != nil: writtenOf(n.kids[^1]) else: "")
  of nFloor, nCeil, nRound:
    let (l, r) = case n.kind
                 of nFloor: ("\\lfloor", "\\rfloor")
                 of nCeil: ("\\lceil", "\\rceil")
                 else: ("\\lfloor", "\\rceil")
    if n.asInt: "\\bold{" & l & "} " & writtenOf(n.kids[0]) & " \\bold{" & r & "}"
    else: l & " " & writtenOf(n.kids[0]) & " " & r
  of nRel: writtenOf(n.kids[0]) & " " & n.ropText & " " & writtenOf(n.kids[1])
  of nLogic: writtenOf(n.kids[0]) & " " & $n.lop & " " & writtenOf(n.kids[1])
  of nMerge: writtenOf(n.kids[0]) & " \\merge " & writtenOf(n.kids[1])
  of nTypedAs:
    var bs: seq[string]
    for i, nm in n.taNames: bs.add nm & " \\colon " & typeText(n.taTypes[i])
    "\\left. " & writtenOf(n.kids[0]) & " \\right|_{" & bs.join(", ") & "}"
  of nNot: "\\lnot " & writtenOf(n.kids[0])
  of nFact: writtenOf(n.kids[0]) & "!"
  of nCard: "\\#(" & writtenBare(n.kids[0]) & ")"
  of nCharLen: "\\l_{" & writtenBare(n.kids[0]) & "}"
  of nBinom: "\\binom{" & writtenOf(n.kids[0]) & "}{" & writtenOf(n.kids[1]) & "}"
  of nCases:
    var parts: seq[string]
    for p in 0 .. n.kids.len div 2:
      if 2 * p + 1 < n.kids.len:
        parts.add writtenOf(n.kids[2 * p]) & " & \\operatorname{if} " & writtenOf(n.kids[2 * p + 1])
      else: parts.add writtenOf(n.kids[2 * p]) & " & \\operatorname{otherwise}"
    "\\begin{cases} " & parts.join(" \\\\ ") & " \\end{cases}"
  of nTuple:
    if n.inPlaceTemplate: return exprTextBare(n)
    var parts: seq[string]
    for k in n.kids: parts.add writtenOf(k)
    "(" & parts.join(", ") & ")"
  of nGraphSet:
    var parts: seq[string]
    for k in n.kids: parts.add writtenOf(k)
    "\\bold{\\lbrace} " & parts.join(", ") & " \\bold{\\rbrace}"
  of nEdge:
    if n.relOp == "\\xrightarrow" and n.kids.len > 2 and n.kids[2] != nil:
      writtenOf(n.kids[0]) & " \\xrightarrow{" & writtenOf(n.kids[2]) & "} " & writtenOf(n.kids[1])
    else: writtenOf(n.kids[0]) & " " & n.relOp & " " & writtenOf(n.kids[1])
  of nNodeId:
    "\\overparen{" & writtenOf(n.kids[0]) & " \\colon " & writtenOf(n.kids[1]) & "}"
  of nNabla:
    (case n.nablaOp
     of "grad": (if n.nablaVars.len > 0: "\\nabla_{" & n.nablaVars.join(", ") & "} " else: "\\nabla ")
     of "div": "\\nabla \\cdot "
     of "curl": "\\nabla \\times "
     else: "\\nabla^{2} ") & writtenOf(n.kids[0])
  of nWhen:
    (if n.whenParens: "(" & writtenOf(n.kids[0]) & ")" else: "[" & writtenOf(n.kids[0]) & "]") &
      " \\mapsto (" & writtenOf(n.kids[1]) & ")"
  of nFallback:
    var parts: seq[string]
    for k in n.kids:
      parts.add(if k != nil and k.kind in {nWhen, nFallback} and not k.inParens: "(" & writtenOf(k) & ")"
                else: writtenOf(k))
    parts.join(" \\rightarrowtriangle ")
  of nPath:
    "(" & writtenOf(n.kids[0]) & (if n.pathRound: " \\looparrowleft " else: " \\leadsto ") &
      writtenOf(n.kids[1]) & ") \\in " & writtenOf(n.kids[2])
  of nMatrix, nIdentity, nNorm, nInner, nTranspose, nStr, nIndex, nBrace, nBold, nAccess: exprTextBare(n)
  of nUnsupported:
    if n.sides.len == 2: writtenOf(n.sides[0]) & " " & n.sign & " " & writtenOf(n.sides[1]) else: ".."

proc nodeName(n: Node): string =
  case n.kind
  of nSym: n.sym
  of nStyled: "\\" & n.style & "{" & n.sname & "}"
  else: ""

proc usesNames(n: Node; names: HashSet[string]): bool =
  if n.isNil or names.len == 0: return false
  if n.kind in {nSym, nStyled} and nodeName(n) in names: return true
  if n.kind == nCall:
    if usesNames(n.power, names) or usesNames(n.base, names) or usesNames(n.times, names): return true
  if n.kind == nLimit:
    var inner = names
    inner.excl n.limVar
    return usesNames(n.kids[0], names) or (n.kids.len > 1 and usesNames(n.kids[1], inner))
  if n.kind == nAccess:
    for st in n.steps:
      if usesNames(st.pos, names) or usesNames(st.cons, names): return true
  if n.kind == nBrace:
    for s in n.slots:
      if usesNames(s, names): return true
    for g in n.given:
      if usesNames(g, names): return true
  for k in n.kids:
    if usesNames(k, names): return true
  false

proc envNames(env: LimEnv): HashSet[string] =
  if env.v.len > 0: result.incl env.v
  for k in env.names.keys: result.incl k
  for k in env.lists.keys: result.incl k

proc valueCst(v: Value; what: string): Cst =
  let x = numOf(v)
  case x.kind
  of vkInt: cRat(rb(bigOf(x)))
  of vkFloat:
    if x.f != x.f: undefinedResult(what)
    if abs(x.f) == Inf:
      cannotWorkOut("inf inside a limit (" & what & "); a limit at infinity is written x \\to \\infty")
    let (m, e) = decompose(x.f)
    if e >= 0: cRat(rb(m shl e)) else: cRat(rat(m, toBig(1) shl (-e)))
  else: fail("Cannot use " & x.oldKindName & " as a number")

proc decimalCst(text, what: string): Cst =
  var s = text.strip
  var neg = false
  if s.len > 0 and s[0] == '-':
    neg = true
    s = s[1 .. ^1]
  let p = s.find('.')
  let (ip, fp) = if p < 0: (s, "") else: (s[0 ..< p], s[p + 1 .. ^1])
  let digits = ip & fp
  if digits.len == 0 or not digits.allCharsInSet(Digits):
    fail("The number " & what & " is not written as digits with a decimal point (" & text & ").")
  let r = rat(parseBigInt(digits), pow(toBig(10), fp.len))
  cRat(if neg: -r else: r)

proc numCst(n: Node): Cst =
  if n.decimal:
    if n.written.len > 0: return decimalCst(n.written, exprText(n))
    let t = plainFloat(n.num)
    var sig = ""
    for c in t:
      if c in Digits: sig.add c
    sig = sig.strip(leading = true, trailing = false, chars = {'0'})
    sig = sig.strip(leading = false, trailing = true, chars = {'0'})
    if sig.len > 15:
      fail("In a limit a number written with a decimal point is that decimal, exactly, and " & t & " has more than " &
          "the 15 digits that can be kept exactly: write it as a fraction, \\frac{a}{b}.")
    return decimalCst(t, exprText(n))
  if n.ivalOk: return cRat(ri(n.ival))
  cRat(rb(parseBigInt(n.bigText)))

proc toLx(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lx
proc toLc(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lc
proc cstOf(x: Lx; what: string): Cst
proc lcConstTruth(c: Lc; what: string): bool

proc limitCst(rt: Runtime; n: Node; sc: Scope): tuple[kind: int, c: Cst]

proc constLx(rt: Runtime; n: Node; sc: Scope): Lx =
  lxC(valueCst(rt.eval(n, sc), writtenOf(n)))

proc fnLx(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lx =
  let name = n.fname
  if (env.v.len > 0 and name == env.v) or name in env.names:
    fail(name & " is a number in " & writtenOf(n) & ", not a function: " & name &
         "(..) calls it. A product is written with \\cdot: " & name & " \\cdot (..).")
  let fn = rt.funcOf(name)
  if fn != nil:
    if traceOn: traceRead("call", name)
    if env.depth > 40: cannotWorkOut("a function that calls itself, in a limit (" & name & ")")
    var inner = LimEnv(v: "", depth: env.depth + 1)
    for k, p in fn.params:
      if k >= n.kids.len: fail("The call " & writtenOf(n) & " has too few arguments.")
      inner.names[p] = toLx(rt, n.kids[k], sc, env)
    return toLx(rt, fn.body, rt.globals, inner)
  var args: seq[Lx]
  for a in n.kids: args.add toLx(rt, a, sc, env)
  proc one(): Lx =
    if args.len != 1: cannotWorkOut("the call " & writtenOf(n) & ", in a limit")
    args[0]
  var r: Lx
  case name
  of "\\sin": r = lxFnOf("sin", one())
  of "\\cos": r = lxFnOf("cos", one())
  of "\\tan": r = lxFnOf("tan", one())
  of "\\cot": r = lxFnOf("cot", one())
  of "\\sec": r = lxFnOf("sec", one())
  of "\\csc": r = lxFnOf("csc", one())
  of "\\arcsin": r = lxFnOf("asin", one())
  of "\\arccos": r = lxFnOf("acos", one())
  of "\\arctan": r = lxFnOf("atan", one())
  of "\\sinh": r = lxFnOf("sinh", one())
  of "\\cosh": r = lxFnOf("cosh", one())
  of "\\tanh": r = lxFnOf("tanh", one())
  of "\\exp": r = lxFnOf("exp", one())
  of "\\ln": r = lxFnOf("ln", one())
  of "\\lg": r = lx2(lxDiv, lxFnOf("ln", one()), lxC(cLn(cInt(2))))
  of "\\log":
    let b = if n.base != nil: toLx(rt, n.base, sc, env) else: lxC(cInt(10))
    r = lx2(lxDiv, lxFnOf("ln", one()), lxFnOf("ln", b))
  of "\\min", "\\max":
    if args.len < 2: cannotWorkOut("the call " & writtenOf(n) & " (of a list), in a limit")
    let k = if name in ["\\min"]: lxMin else: lxMax
    r = args[0]
    for a in args[1 .. ^1]: r = lx2(k, r, a)
  of "\\operatorname{mod}", "\\bmod":
    if args.len != 2: cannotWorkOut("the call " & writtenOf(n) & ", in a limit")
    r = lx2(lxMod, args[0], args[1])
  else:
    cannotWorkOut("the function " & name & " in a limit")
  if n.power != nil:
    let pc = cstOf(toLx(rt, n.power, sc, LimEnv(depth: env.depth)), writtenOf(n))
    if not pc.isRat or not pc.ratOf.isInt or pc.ratOf.num < toBig(1):
      let power = writtenOf(n.power)
      fail(writtenOf(n) & ": " & notACount(name, power & " is not one", name & "(..)", power))
    r = lx2(lxPow, r, lxC(pc))
  r

const readKinds = {nNum, nSym, nStyled, nParens, nNeg, nBin, nFrac, nSqrt, nRoot, nCall, nAbs,
                   nFloor, nCeil, nRound, nCases, nLimit}

proc boundLocally(rt: Runtime; sc: Scope; nm: string): bool =
  var s = sc
  while s != nil and s != rt.globals:
    if s.vars.getOrDefault(nm, nil) != nil: return true
    s = s.parent
  false

proc toLx(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lx =
  if n.isNil: fail("A limit's body is missing a part.")
  let names = envNames(env)
  if not usesNames(n, names) and n.kind notin readKinds:
    return constLx(rt, n, sc)
  case n.kind
  of nNum: lxC(numCst(n))
  of nSym, nStyled:
    let nm = nodeName(n)
    if env.v.len > 0 and nm == env.v: return Lx(kind: lxVar)
    if nm in env.names: return env.names[nm]
    if nm in env.lists:
      cannotWorkOut("the list " & nm & " used other than by the positions of its numbers (" & nm &
             "_{\\small{1}}), in a derivative")
    if n.kind == nSym:
      case n.sym
      of "\\pi": return lxC(cPi())
      of "\\infty":
        cannotWorkOut("\\infty inside a limit's body (a limit at infinity is written x \\to \\infty)")
      else: discard
    elif n.style == "mathrm" and n.sname == "e" and sc.lookup(nm).isNil:
      return lxC(cE())
    if nm in rt.defBodies and not boundLocally(rt, sc, nm):
      let body = rt.defBodies[nm]
      if body.kind in readKinds:
        if traceOn: traceRead("read", nm)
        if env.depth > 40: cannotWorkOut("definitions nested more than 40 deep, in a limit (" & nm & ")")
        return toLx(rt, body, rt.globals, LimEnv(v: "", depth: env.depth + 1))
    constLx(rt, n, sc)
  of nParens: toLx(rt, n.kids[0], sc, env)
  of nNeg: Lx(kind: lxNeg, k: @[toLx(rt, n.kids[0], sc, env)])
  of nBin:
    let a = toLx(rt, n.kids[0], sc, env)
    let b = toLx(rt, n.kids[1], sc, env)
    case n.bop
    of boAdd: lx2(lxAdd, a, b)
    of boSub: lx2(lxSub, a, b)
    of boMul: lx2(lxMul, a, b)
    of boDiv: lx2(lxDiv, a, b)
    of boPow: lx2(lxPow, a, b)
    of boMod: lx2(lxMod, a, b)
    of boOdot, boOtimes, boBoxdot, boCross, boCup, boCap, boUplus, boSetminus, boSqcap:
      cannotWorkOut("the operator " & $n.bop & " in a limit's body")
  of nFrac: lx2(lxDiv, toLx(rt, n.kids[0], sc, env), toLx(rt, n.kids[1], sc, env))
  of nSqrt: Lx(kind: lxRoot, rootN: 2, k: @[toLx(rt, n.kids[0], sc, env)])
  of nRoot:
    if usesNames(n.kids[0], names): cannotWorkOut("a root whose index depends on the limit's variable")
    let ic = cstOf(toLx(rt, n.kids[0], sc, LimEnv(depth: env.depth)), writtenOf(n))
    if not ic.isRat or not ic.ratOf.isInt:
      cannotWorkOut("a root of an index that is not whole, in a limit")
    let kb = ic.ratOf.num
    if kb < toBig(1) or toBig(1024) < kb:
      fail("\\sqrt[" & $kb & "]{..}: the index of a root is a whole number from 1 to 1024.")
    Lx(kind: lxRoot, rootN: int(kb.toInt64), k: @[toLx(rt, n.kids[1], sc, env)])
  of nAbs: Lx(kind: lxAbs, k: @[toLx(rt, n.kids[0], sc, env)])
  of nFloor: Lx(kind: lxFloor, k: @[toLx(rt, n.kids[0], sc, env)])
  of nFact: Lx(kind: lxFact, k: @[toLx(rt, n.kids[0], sc, env)])
  of nBinom: lx2(lxBinom, toLx(rt, n.kids[0], sc, env), toLx(rt, n.kids[1], sc, env))
  of nCeil: Lx(kind: lxCeil, k: @[toLx(rt, n.kids[0], sc, env)])
  of nRound: Lx(kind: lxRound, k: @[toLx(rt, n.kids[0], sc, env)])
  of nCall:
    if n.fname == "\\mathds{I}" and n.kids.len == 1 and usesNames(n, names):
      return Lx(kind: lxCases, k: @[lxC(cOne()), lxC(cZero())],
                conds: @[toLc(rt, n.kids[0], sc, env)])
    if not usesNames(n, names) and not rt.hasFunc(n.fname) and
       n.fname notin ["\\sin", "\\cos", "\\tan", "\\cot", "\\sec", "\\csc", "\\arcsin", "\\arccos",
                      "\\arctan", "\\sinh", "\\cosh", "\\tanh", "\\exp", "\\ln", "\\lg", "\\log"]:
      return constLx(rt, n, sc)
    fnLx(rt, n, sc, env)
  of nCases:
    var r = Lx(kind: lxCases)
    for p in 0 .. n.kids.len div 2:
      let v = unparen(n.kids[2 * p])
      r.k.add (if v.kind == nSym and v.sym == "\\varnothing": Lx(kind: lxNone) else: toLx(rt, v, sc, env))
      if 2 * p + 1 < n.kids.len: r.conds.add toLc(rt, n.kids[2 * p + 1], sc, env)
    r
  of nIndex:
    var keys: seq[Node]
    var r = n
    while r != nil and r.kind == nIndex:
      keys.add r.kids[1]
      r = r.kids[0]
    if r != nil and r.kind in {nSym, nStyled} and nodeName(r) in env.lists:
      var t = env.lists[nodeName(r)]
      for q in countdown(keys.high, 0):
        let key = keys[q]
        if usesNames(key, names) or t.leaf != nil:
          cannotWorkOut("the list " & nodeName(r) & " used other than by the positions of its numbers (" &
                 nodeName(r) & "_{\\small{1}}), in a derivative")
        let kv = numOf(rt.eval(key, sc))
        var k: int64
        if kv.kind == vkInt and not kv.isBig: k = kv.i
        elif kv.kind == vkFloat and kv.f == trunc(kv.f) and abs(kv.f) < 1e15: k = int64(kv.f)
        else: fail("A position is a whole number: " & writtenOf(key) & " is " & $kv & ".")
        let ix = if k >= 1: k - 1 else: int64(t.items.len) + k - 1
        if ix < 0 or ix >= int64(t.items.len):
          fail(writtenOf(n) & " is past the end of " & nodeName(r) & ", which has " &
               $t.items.len & " element" & (if t.items.len == 1: "" else: "s") & ".")
        t = t.items[int(ix)]
      if t.leaf.isNil:
        cannotWorkOut("the list " & writtenOf(n) & " used whole, in a derivative")
      return t.leaf
    cannotWorkOut("a limit of " & writtenOf(n))
  of nAccess:
    let root = n.kids[0]
    if root != nil and root.kind in {nSym, nStyled} and nodeName(root) in env.lists:
      var t = env.lists[nodeName(root)]
      for st in n.steps:
        if st.fam != "idx" or st.name.len > 0 or st.pos != nil or st.cons != nil or t.leaf != nil:
          cannotWorkOut("the list " & nodeName(root) & " used other than by the positions of its numbers (" &
                 nodeName(root) & "_{\\small{1}}), in a derivative")
        let k = if st.lit >= 1: st.lit - 1 else: int64(t.items.len) + st.lit - 1
        if k < 0 or k >= int64(t.items.len):
          fail(writtenOf(n) & " is past the end of " & nodeName(root) & ", which has " &
               $t.items.len & " element" & (if t.items.len == 1: "" else: "s") & ".")
        t = t.items[int(k)]
      if t.leaf.isNil:
        cannotWorkOut("the list " & writtenOf(n) & " used whole, in a derivative")
      return t.leaf
    cannotWorkOut("a limit of " & writtenOf(n))
  of nLimit:
    if usesNames(n, names): cannotWorkOut("a limit inside a limit's body that uses the outer variable")
    let (k, c) = limitCst(rt, n, sc)
    if k != 0: cannotWorkOut("a limit inside a limit's body that is inf or -inf")
    lxC(c)
  else:
    cannotWorkOut("a limit of " & writtenOf(n))

proc toLcBody(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lc

proc toLc(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lc =
  let names = envNames(env)
  if not usesNames(n, names):
    var exact = false
    case n.kind
    of nParens, nNot, nLogic: exact = true
    of nRel:
      if n.rop in {roEq, roNe, roLt, roGt, roLe, roGe}:
        exact = true
        for side in [n.kids[0], n.kids[1]]:
          if side.isNil or side.kind == nRel: continue
          let sv = rt.eval(side, sc)
          if sv.isNil or sv.kind notin {vkInt, vkFloat}: exact = false
    else: discard
    if not exact:
      let v = rt.eval(n, sc)
      if v.kind != vkBool:
        fail("What follows \\operatorname{if} is a statement, true or false: " & writtenOf(n) & " is not one.")
      return Lc(kind: lcConst, truth: v.b)
    return Lc(kind: lcConst, truth: lcConstTruth(toLcBody(rt, n, sc, env), writtenOf(n)))
  toLcBody(rt, n, sc, env)

proc toLcBody(rt: Runtime; n: Node; sc: Scope; env: LimEnv): Lc =
  case n.kind
  of nParens: toLc(rt, n.kids[0], sc, env)
  of nNot: Lc(kind: lcNot, a: toLc(rt, n.kids[0], sc, env))
  of nLogic:
    let k = case n.lop
            of loAnd: lcAnd
            of loOr: lcOr
            of loXor: lcXor
    Lc(kind: k, a: toLc(rt, n.kids[0], sc, env), b: toLc(rt, n.kids[1], sc, env))
  of nRel:
    if n.rop in {roIn, roNotIn, roNi}:
      cannotWorkOut("\\in with the variable of a limit or an integral, in a \\begin{cases}")
    let (ln, rn) = (n.kids[0], n.kids[1])
    if chained(n):
      let first = Lc(kind: lcRel, rop: n.rop, l: toLx(rt, ln, sc, env), r: toLx(rt, rn.kids[0], sc, env))
      return Lc(kind: lcAnd, a: first, b: toLc(rt, rn, sc, env))
    Lc(kind: lcRel, rop: n.rop, l: toLx(rt, ln, sc, env), r: toLx(rt, rn, sc, env))
  else:
    cannotWorkOut("the condition " & writtenOf(n) & ", in a limit")

proc lcConstTruth(c: Lc; what: string): bool =
  case c.kind
  of lcConst: c.truth
  of lcNot: not lcConstTruth(c.a, what)
  of lcAnd: lcConstTruth(c.a, what) and lcConstTruth(c.b, what)
  of lcOr: lcConstTruth(c.a, what) or lcConstTruth(c.b, what)
  of lcXor: lcConstTruth(c.a, what) xor lcConstTruth(c.b, what)
  of lcRel:
    let s = cCmp(cstOf(c.l, what), cstOf(c.r, what))
    case c.rop
    of roEq: s == 0
    of roNe: s != 0
    of roLt: s < 0
    of roGt: s > 0
    of roLe: s <= 0
    of roGe: s >= 0
    else: false

proc wholeOf(v: Cst; who: string): BigInt =
  if v.isRat:
    if v.ratOf.isInt: return v.ratOf.num
  else:
    let f = cFloor(v)
    if cSign(cSub(v, cRat(rb(f)))) == 0: return f
  fail(who & " needs a whole number; got " & $newFloat(cToFloat(v)) & ".")

const factCap = 1000

proc factCst(v: Cst): Cst =
  let n = wholeOf(v, "A factorial")
  if n.isNeg: fail("A factorial needs a whole number >= 0; got " & $n & ".")
  if toBig(factCap) < n: cannotWorkOut("a factorial of more than " & $factCap & ", in a limit")
  var f = toBig(1)
  for i in 2'i64 .. n.toInt64: f = f * toBig(i)
  cRat(rb(f))

proc binomCst(nv, kv: Cst): Cst =
  let n = wholeOf(nv, "A binomial coefficient")
  let k = wholeOf(kv, "A binomial coefficient")
  if k.isNeg: return cZero()
  var big = n
  var neg = false
  if not n.isNeg:
    if cmp(k, n) > 0: return cZero()
  else:
    big = k - n - toBig(1)
    neg = not floorDivMod(k, toBig(2)).r.isZero
  let other = big - k
  let m = if cmp(other, k) < 0: other else: k
  if toBig(factCap) < m: cannotWorkOut("a binomial coefficient \\binom{n}{k} with k and n - k both more than " &
                                       $factCap & ", in a limit")
  var r = ri(1)
  for i in 0'i64 ..< m.toInt64:
    r = r * rat(big - toBig(i), toBig(i + 1))
  cRat(if neg: -r else: r)

proc cstOf(x: Lx; what: string): Cst =
  template sub(i: int): Cst = cstOf(x.k[i], what)
  case x.kind
  of lxVar: fail("The point of a limit cannot use its variable: " & what & ".")
  of lxConst: x.c
  of lxAdd: cAdd(sub(0), sub(1))
  of lxSub: cSub(sub(0), sub(1))
  of lxMul: cMul(sub(0), sub(1))
  of lxNeg: cNeg(sub(0))
  of lxDiv:
    let d = sub(1)
    if cSign(d) == 0: divisionByZero("in " & what)
    cDiv(sub(0), d)
  of lxPow, lxRoot:
    let b = sub(0)
    let e = if x.kind == lxRoot: cRat(rat(toBig(1), toBig(int64(x.rootN)))) else: sub(1)
    let sb = cSign(b)
    if sb == 0:
      if cSign(e) > 0: return cZero()
      if cSign(e) == 0: return cOne()
      divisionByZero("in " & what)
    if e.isRat:
      let r = e.ratOf
      if r.isInt or sb > 0: return cPowRat(b, r)
      if x.kind == lxRoot and (x.rootN and 1) == 1: return cNeg(cPowRat(cNeg(b), r))
      undefinedResult("it is not a real number, in " & what)
    if sb < 0: undefinedResult("it is not a real number, in " & what)
    cExp(cMul(e, cLn(b)))
  of lxAbs: (let v = sub(0); if cSign(v) < 0: cNeg(v) else: v)
  of lxFloor: cRat(rb(cFloor(sub(0))))
  of lxCeil: cNeg(cRat(rb(cFloor(cNeg(sub(0))))))
  of lxRound:
    let v = sub(0)
    let h = cRat(rat(toBig(1), toBig(2)))
    if cSign(v) >= 0: cRat(rb(cFloor(cAdd(v, h))))
    else: cNeg(cRat(rb(cFloor(cAdd(cNeg(v), h)))))
  of lxMin, lxMax:
    let (a, b) = (sub(0), sub(1))
    let s = cCmp(a, b)
    if x.kind == lxMin: (if s <= 0: a else: b) else: (if s >= 0: a else: b)
  of lxMod:
    let (a, b) = (sub(0), sub(1))
    if cSign(b) == 0: divisionByZero("in " & what)
    cSub(a, cMul(b, cRat(rb(cFloor(cDiv(a, b))))))
  of lxCases:
    for i, c in x.conds:
      if lcConstTruth(c, what): return cstOf(x.k[i], what)
    cstOf(x.k[^1], what)
  of lxNone: undefinedResult("there is no value (\\varnothing), in " & what)
  of lxFn:
    let v = sub(0)
    case x.fn
    of "sin": cSin(v)
    of "cos": cCos(v)
    of "tan", "cot", "sec", "csc":
      let (s, c) = (cSin(v), cCos(v))
      let (num, den) = case x.fn
                       of "tan": (s, c)
                       of "cot": (c, s)
                       of "sec": (cOne(), c)
                       else: (cOne(), s)
      if cSign(den) == 0: divisionByZero("in " & what)
      cDiv(num, den)
    of "asin", "acos":
      if cCmp(cMul(v, v), cOne()) > 0: undefinedResult("it is not a real number, in " & what)
      let a = cAsin(v)
      if x.fn == "asin": a else: cSub(cScale(cPi(), rat(toBig(1), toBig(2))), a)
    of "atan": cAtan(v)
    of "exp": cExp(v)
    of "ln":
      let s = cSign(v)
      if s == 0: undefinedResult("the logarithm of 0, in " & what)
      if s < 0: undefinedResult("it is not a real number, in " & what)
      cLn(v)
    of "sinh", "cosh", "tanh":
      let (p, m) = (cExp(v), cExp(cNeg(v)))
      case x.fn
      of "sinh": cScale(cSub(p, m), rat(toBig(1), toBig(2)))
      of "cosh": cScale(cAdd(p, m), rat(toBig(1), toBig(2)))
      else: cDiv(cSub(p, m), cAdd(p, m))
    else: cannotWorkOut("the function " & x.fn & " in a limit")
  of lxFact: factCst(sub(0))
  of lxBinom: binomCst(sub(0), sub(1))

type
  LimState = object
    ctx: SCtx
    varSer: Ser
    vars: seq[Ser]
    hint: string

proc lxSer(x: Lx; st: LimState): Ser
proc seqHasVar(x: Lx): bool

proc anyVar(x: Lx): bool =
  if x.isNil: return false
  if x.kind == lxVar: return true
  for k in x.k:
    if anyVar(k): return true
  for c in x.conds:
    var stack = @[c]
    while stack.len > 0:
      let d = stack.pop
      if d.isNil: continue
      if d.kind == lcRel:
        if anyVar(d.l) or anyVar(d.r): return true
      else:
        stack.add d.a
        stack.add d.b
  false

proc lcTruth(c: Lc; st: LimState): bool =
  case c.kind
  of lcConst: c.truth
  of lcNot: not lcTruth(c.a, st)
  of lcAnd: lcTruth(c.a, st) and lcTruth(c.b, st)
  of lcOr: lcTruth(c.a, st) or lcTruth(c.b, st)
  of lcXor: lcTruth(c.a, st) xor lcTruth(c.b, st)
  of lcRel:
    let s = eventualSign(sub(lxSer(c.l, st), lxSer(c.r, st), st.ctx))
    case c.rop
    of roEq: s == 0
    of roNe: s != 0
    of roLt: s < 0
    of roGt: s > 0
    of roLe: s <= 0
    of roGe: s >= 0
    else: false

proc continuousLx(x: Lx): bool =
  if x.isNil: return true
  if x.kind in {lxFloor, lxCeil, lxRound, lxMod, lxCases, lxFact, lxBinom}: return false
  for k in x.k:
    if not continuousLx(k): return false
  true

proc realWhole(x: Lx; st: LimState; who: string): Cst =
  let a = lxSer(x, st)
  for t in a.t:
    if t.s.key != scOne().key or not t.osc.isNil:
      if continuousLx(x):
        domain(who & " of a value that is not a whole number (" & who & " is defined at the whole numbers only" &
               (if st.hint.len > 0: "; " & st.hint else: "") & ")")
      notRead(who & " of a value made with a floor, a ceiling, a rounding, a remainder, a " &
              "\\begin{cases} or a factorial, " &
              "over the real numbers")
  if a.hasErr: needMore()
  if a.t.len == 0: cZero() else: a.t[0].c

proc polyCoefs(x: Lx): tuple[ok: bool, c: seq[Cst]] =
  if not seqHasVar(x): return (true, @[cstOf(x, "a limit")])
  proc addP(a, b: seq[Cst]; sign: int): seq[Cst] =
    for i in 0 ..< max(a.len, b.len):
      let u = if i < a.len: a[i] else: cZero()
      let v = if i < b.len: b[i] else: cZero()
      result.add (if sign > 0: cAdd(u, v) else: cSub(u, v))
  proc mulP(a, b: seq[Cst]): seq[Cst] =
    if a.len + b.len > 66: return @[]
    result = newSeq[Cst](a.len + b.len - 1)
    for i in 0 ..< result.len: result[i] = cZero()
    for i, u in a:
      for j, v in b: result[i + j] = cAdd(result[i + j], cMul(u, v))
  case x.kind
  of lxVar: (true, @[cZero(), cOne()])
  of lxAdd, lxSub:
    let p = polyCoefs(x.k[0])
    let q = polyCoefs(x.k[1])
    if not (p.ok and q.ok): return (false, @[])
    (true, addP(p.c, q.c, (if x.kind == lxAdd: 1 else: -1)))
  of lxNeg:
    let p = polyCoefs(x.k[0])
    if not p.ok: return (false, @[])
    (true, addP(@[], p.c, -1))
  of lxMul:
    let p = polyCoefs(x.k[0])
    let q = polyCoefs(x.k[1])
    if not (p.ok and q.ok): return (false, @[])
    let r = mulP(p.c, q.c)
    (r.len > 0, r)
  of lxDiv:
    if seqHasVar(x.k[1]): return (false, @[])
    let d = cstOf(x.k[1], "a limit")
    if cSign(d) == 0: return (false, @[])
    let p = polyCoefs(x.k[0])
    if not p.ok: return (false, @[])
    var r: seq[Cst]
    for c in p.c: r.add cDiv(c, d)
    (true, r)
  of lxPow:
    if seqHasVar(x.k[1]): return (false, @[])
    let e = cstOf(x.k[1], "a limit")
    if not e.isRat or not e.ratOf.isInt or e.ratOf.sgn < 0 or cmpR(e.ratOf, ri(64)) > 0: return (false, @[])
    let p = polyCoefs(x.k[0])
    if not p.ok: return (false, @[])
    var r = @[cOne()]
    for _ in 1 .. ratInt(e.ratOf):
      r = mulP(r, p.c)
      if r.len == 0: return (false, @[])
    (true, r)
  else: (false, @[])

proc wholePoly(x: Lx; st: LimState; who: string): tuple[deg, sign: int, c0: Cst] =
  var (ok, c) = polyCoefs(x)
  if not ok:
    notRead(who & " of something other than a polynomial in the variable, over the whole numbers")
  while c.len > 1 and c[^1].isZero: c.setLen(c.len - 1)
  for q in c:
    if not q.isRat:
      notRead(who & " of a polynomial in the variable whose coefficients are not all rational numbers")
  let deg = c.len - 1
  for m in 0 .. deg:
    let nv = ri(st.ctx.seqJ + st.ctx.seqP * int64(m))
    var v = ri(0)
    var pw = ri(1)
    for q in c:
      v = v + q.ratOf * pw
      pw = pw * nv
    if not v.isInt:
      domain(who & " of a number that is not whole, at whole numbers as large as one likes")
  var sign = c[deg].ratOf.sgn
  if st.ctx.seqDir < 0 and (deg and 1) == 1: sign = -sign
  (deg, sign, c[0])

proc fallingS(x: Ser; k: int; ctx: SCtx): Ser =
  result = sConst(cOne())
  for i in 0 ..< k:
    result = mul(result, series.sub(x, sConst(cInt(i)), ctx), ctx)
  result = scaleC(result, cInv(factCst(cInt(k))))

proc factSer(x: Lx; st: LimState): Ser =
  let ctx = st.ctx
  if ctx.seqDir == 0: return sConst(factCst(realWhole(x.k[0], st, "a factorial")))
  let g = wholePoly(x.k[0], st, "a factorial")
  if g.deg == 0: return sConst(factCst(g.c0))
  if g.sign < 0: domain("a factorial of a number below 0")
  expS(lnFactS(lxSer(x.k[0], st), ctx), ctx)

proc binomSer(x: Lx; st: LimState): Ser =
  let ctx = st.ctx
  if ctx.seqDir == 0:
    let nv = realWhole(x.k[0], st, "a binomial coefficient")
    return sConst(binomCst(nv, realWhole(x.k[1], st, "a binomial coefficient")))
  let gn = wholePoly(x.k[0], st, "a binomial coefficient")
  let gk = wholePoly(x.k[1], st, "a binomial coefficient")
  if gk.deg == 0:
    if gn.deg == 0: return sConst(binomCst(gn.c0, gk.c0))
    if gk.c0.ratOf.sgn < 0: return sZero()
    if cmpR(gk.c0.ratOf, ri(200)) > 0:
      notRead("a binomial coefficient \\binom{N}{k} with a k of more than 200")
    return fallingS(lxSer(x.k[0], st), ratInt(gk.c0.ratOf), ctx)
  if gk.sign < 0: return sZero()
  if gn.sign <= 0 or gn.deg == 0:
    if gn.deg == 0 and gn.c0.ratOf.sgn >= 0: return sZero()
    notRead("a binomial coefficient \\binom{N}{k} with k growing and N below 0")
  let gd = wholePoly(lx2(lxSub, x.k[0], x.k[1]), st, "a binomial coefficient")
  if gd.deg == 0:
    if gd.c0.ratOf.sgn < 0: return sZero()
    if cmpR(gd.c0.ratOf, ri(200)) > 0:
      notRead("a binomial coefficient \\binom{N}{k} with an N - k of more than 200")
    return fallingS(lxSer(x.k[0], st), ratInt(gd.c0.ratOf), ctx)
  if gd.sign < 0: return sZero()
  let nS = lxSer(x.k[0], st)
  let kS = lxSer(x.k[1], st)
  let l = series.sub(series.sub(lnFactS(nS, ctx), lnFactS(kS, ctx), ctx),
                   lnFactS(series.sub(nS, kS, ctx), ctx), ctx)
  expS(l, ctx)

proc seqPow(x: Lx; b, es: Ser; st: LimState): Ser =
  let ctx = st.ctx
  if b.isExactZero:
    let g = eventualSign(es)
    if g > 0: return sZero()
    if g < 0: domain(zeroPower)
    notRead("0 to a power that is not settled above or below 0, over the whole numbers")
  let w = wholePoly(x.k[1], st, "a number below 0 to a power")
  for q in polyCoefs(x.k[1]).c:
    if not q.ratOf.isInt:
      notRead("a number below 0 to a power that is a polynomial in n whose coefficients are not all whole, " &
              "over the whole numbers")
  if (ctx.seqP and 1) == 1:
    var e = newException(NeedPeriod, "a period is needed")
    e.period = 2
    raise e
  var v = ri(0)
  var pw = ri(1)
  for q in polyCoefs(x.k[1]).c:
    v = v + q.ratOf * pw
    pw = pw * ri(ctx.seqJ)
  discard w
  let mag = expS(mul(es, lnS(neg(b), ctx), ctx), ctx)
  if floorDivMod(v.num, toBig(2)).r.isZero: mag else: neg(mag)

proc lxSer(x: Lx; st: LimState): Ser =
  let ctx = st.ctx
  template sub(i: int): Ser = lxSer(x.k[i], st)
  case x.kind
  of lxVar: (if x.vi == 0: st.varSer else: st.vars[x.vi - 1])
  of lxConst: sConst(x.c)
  of lxAdd: add(sub(0), sub(1), ctx)
  of lxSub: series.sub(sub(0), sub(1), ctx)
  of lxMul: mul(sub(0), sub(1), ctx)
  of lxDiv: divS(sub(0), sub(1), ctx)
  of lxNeg: neg(sub(0))
  of lxPow:
    let e = x.k[1]
    if e.kind == lxConst: return powS(sub(0), e.c, ctx)
    if not anyVar(e): return powS(sub(0), cstOf(e, "a power"), ctx)
    let b = sub(0)
    let es = sub(1)
    if ctx.seqDir != 0 and (b.isExactZero or eventualSign(b) < 0):
      return seqPow(x, b, es, st)
    if b.isExactZero or eventualSign(b) < 0:
      var changes = false
      for t in es.t:
        if t.s.key != scOne().key or not t.osc.isNil: changes = true
      if not changes:
        if es.hasErr: needMore()
        return powS(b, (if es.t.len == 0: cZero() else: es.t[0].c), ctx)
      let what = if b.isExactZero: "0" else: "a number below 0"
      if not continuousLx(x.k[1]):
        notRead(what & " to a power made with a floor, a ceiling, a rounding, a remainder, a " &
                "\\begin{cases} or a factorial")
      domain(what & " to a power that changes near the point")
    expS(mul(es, lnS(b, ctx), ctx), ctx)
  of lxRoot: rootS(sub(0), x.rootN, ctx)
  of lxAbs: absS(sub(0))
  of lxFloor: floorS(sub(0), ctx, 0)
  of lxCeil: floorS(sub(0), ctx, 1)
  of lxRound: floorS(sub(0), ctx, 2)
  of lxMin, lxMax:
    let (a, b) = (sub(0), sub(1))
    let s = eventualSign(series.sub(a, b, ctx))
    if x.kind == lxMin: (if s <= 0: a else: b) else: (if s >= 0: a else: b)
  of lxMod:
    let (a, b) = (sub(0), sub(1))
    series.sub(a, mul(b, floorS(divS(a, b, ctx), ctx, 0), ctx), ctx)
  of lxFact: factSer(x, st)
  of lxBinom: binomSer(x, st)
  of lxCases:
    for i, c in x.conds:
      if lcTruth(c, st): return lxSer(x.k[i], st)
    lxSer(x.k[^1], st)
  of lxNone: domain("no value (\\varnothing)")
  of lxFn:
    let a = sub(0)
    case x.fn
    of "sin": sinS(a, ctx)
    of "cos": cosS(a, ctx)
    of "tan": divS(sinS(a, ctx), cosS(a, ctx), ctx)
    of "cot": divS(cosS(a, ctx), sinS(a, ctx), ctx)
    of "sec": invS(cosS(a, ctx), ctx)
    of "csc": invS(sinS(a, ctx), ctx)
    of "asin", "acos":
      let y = series.sub(sConst(cOne()), mul(a, a, ctx), ctx)
      let s = eventualSign(y)
      var r: Ser
      if s < 0: domain(farArc)
      if s == 0:
        let (_, c) = limitOf(a)
        r = sConst(cAsin(c))
      else:
        r = atanS(mul(a, powS(y, cRat(rat(toBig(-1), toBig(2))), ctx), ctx), ctx)
      if x.fn == "asin": r
      else: series.sub(sConst(cScale(cPi(), rat(toBig(1), toBig(2)))), r, ctx)
    of "atan": atanS(a, ctx)
    of "exp": expS(a, ctx)
    of "ln": lnS(a, ctx)
    of "sinh", "cosh", "tanh":
      let p = expS(a, ctx)
      let m = expS(neg(a), ctx)
      case x.fn
      of "sinh": scaleC(series.sub(p, m, ctx), cRat(rat(toBig(1), toBig(2))))
      of "cosh": scaleC(add(p, m, ctx), cRat(rat(toBig(1), toBig(2))))
      else: divS(series.sub(p, m, ctx), add(p, m, ctx), ctx)
    else: notRead("the function " & x.fn)

type
  SideKind = enum skFinite, skPosInf, skNegInf, skOsc, skOscWide
  Side = object
    kind: SideKind
    c: Cst
    plain: Cst
    osc: Osc

proc decide(s: Ser): Side =
  if s.t.len == 0 and s.hasErr and toZero(s.err): return Side(kind: skFinite, c: cZero())
  let (k, c0, s0) = leadOf(s)
  case k
  of lkZero: return Side(kind: skFinite, c: cZero())
  of lkPlain:
    let r = scCmp(s0, scOne())
    if r < 0: return Side(kind: skFinite, c: cZero())
    if r == 0: return Side(kind: skFinite, c: c0)
    return Side(kind: (if cSign(c0) > 0: skPosInf else: skNegInf))
  of lkOsc:
    let r = scCmp(s0, scOne())
    if r < 0: return Side(kind: skFinite, c: cZero())
    var plain = cZero()
    var oscs: seq[Cst]
    var osc: Osc
    for t in s.t:
      if t.s.key != s0.key: break
      if t.osc.isNil: plain = t.c
      else:
        oscs.add t.c
        osc = t.osc
    if oscs.len != 1:
      undecided("it is a sum of oscillations that could not be told apart")
    let amp = (if cSign(oscs[0]) < 0: cNeg(oscs[0]) else: oscs[0])
    if r == 0: return Side(kind: skOsc, plain: plain, osc: osc)
    let p = (if cSign(plain) < 0: cNeg(plain) else: plain)
    let d = cCmp(p, amp)
    if d > 0: return Side(kind: (if cSign(plain) > 0: skPosInf else: skNegInf))
    if d < 0: return Side(kind: skOscWide, plain: plain, osc: osc)
    undecided("it grows while it oscillates, and whether it keeps its sign could not be decided")

const limitDepths = [1, 2, 4, 8, 16, 32]

proc sideLimit(lx: Lx; varSer: Ser; hint = ""; seqDir = 0; seqJ, seqP = 0'i64): Side =
  for n in limitDepths:
    let st = LimState(ctx: SCtx(n: n, seqDir: seqDir, seqJ: seqJ, seqP: seqP), varSer: varSer, hint: hint)
    try:
      return decide(lxSer(lx, st))
    except NeedMore:
      discard
  undecided("its series did not settle with " & $limitDepths[^1] & " terms")

proc sideText(pointKind, side: int): string =
  if pointKind > 0: "as the variable grows"
  elif pointKind < 0: "as the variable falls"
  elif side > 0: "from the right"
  else: "from the left"

proc seqLcHasVar(c: Lc): bool
proc seqHasVar(x: Lx): bool =
  if x.isNil: return false
  if x.kind == lxVar: return x.vi == 0
  for k in x.k:
    if seqHasVar(k): return true
  for c in x.conds:
    if seqLcHasVar(c): return true
  false

proc seqLcHasVar(c: Lc): bool =
  if c.isNil: return false
  case c.kind
  of lcRel: seqHasVar(c.l) or seqHasVar(c.r)
  of lcConst: false
  else: seqLcHasVar(c.a) or seqLcHasVar(c.b)

proc linearIn(x: Lx; what: string): tuple[ok: bool, a, b: Cst] =
  if not seqHasVar(x): return (true, cZero(), cstOf(x, what))
  case x.kind
  of lxVar: (true, cOne(), cZero())
  of lxAdd, lxSub:
    let p = linearIn(x.k[0], what)
    let q = linearIn(x.k[1], what)
    if not (p.ok and q.ok): return (false, nil, nil)
    if x.kind == lxAdd: (true, cAdd(p.a, q.a), cAdd(p.b, q.b))
    else: (true, cSub(p.a, q.a), cSub(p.b, q.b))
  of lxNeg:
    let p = linearIn(x.k[0], what)
    if not p.ok: return (false, nil, nil)
    (true, cNeg(p.a), cNeg(p.b))
  of lxMul:
    let (cv, lin) = if seqHasVar(x.k[0]): (x.k[1], x.k[0]) else: (x.k[0], x.k[1])
    if seqHasVar(cv): return (false, nil, nil)
    let c = cstOf(cv, what)
    let p = linearIn(lin, what)
    if not p.ok: return (false, nil, nil)
    (true, cMul(c, p.a), cMul(c, p.b))
  of lxDiv:
    if seqHasVar(x.k[1]): return (false, nil, nil)
    let d = cstOf(x.k[1], what)
    if cSign(d) == 0: return (false, nil, nil)
    let p = linearIn(x.k[0], what)
    if not p.ok: return (false, nil, nil)
    (true, cDiv(p.a, d), cDiv(p.b, d))
  else: (false, nil, nil)

proc smallInt(b: BigInt): int64 =
  if bitLen(b) > 40: cannotWorkOut("a period of more than 10^12 whole numbers, in a limit")
  b.toInt64

proc igcd(a, b: int64): int64 =
  var (x, y) = (abs(a), abs(b))
  while y != 0: (x, y) = (y, x mod y)
  x

proc resText(j, period: int64): string =
  $period & "m" & (if j > 0: " + " & $j else: "")

proc lcm(a, b: int64): int64 =
  let r = a div igcd(a, b) * b
  if r > 100_000: cannotWorkOut("a remainder of n by more than 100000, in a limit over the whole numbers")
  r

proc seqWalkC(c: Lc; j: int64; period: var int64; subst: bool; what: string; dir: int): Lc
proc seqWalk(x: Lx; j: int64; period: var int64; subst: bool; what: string; dir: int): Lx =
  if x.isNil: return x
  case x.kind
  of lxFn:
    if x.fn in ["sin", "cos", "tan", "cot", "sec", "csc"] and seqHasVar(x.k[0]):
      let lin = linearIn(x.k[0], what)
      if lin.ok and cSign(lin.a) != 0:
        let r = cDiv(lin.a, cPi())
        if r.isRat:
          let q = r.ratOf
          let pn = smallInt(q.num)
          let qd = smallInt(q.den)
          if not subst:
            let per = if x.fn in ["tan", "cot"]: qd div igcd(pn, qd) else: 2 * qd div igcd(pn, 2 * qd)
            period = lcm(period, per)
            return x
          let arg = cAdd(cMul(lin.a, cInt(j)), lin.b)
          let sv = cSin(arg)
          let cv = cCos(arg)
          let (num, den) = case x.fn
                           of "sin": (sv, cOne())
                           of "cos": (cv, cOne())
                           of "tan": (sv, cv)
                           of "cot": (cv, sv)
                           of "sec": (cOne(), cv)
                           else: (cOne(), sv)
          if cSign(den) == 0:
            fail("The limit is not defined: " & what & ": over the whole numbers, \\" & x.fn &
                 " is undefined at every n = " & resText(j, period) & ".")
          return lxC(cDiv(num, den))
  of lxPow:
    if not seqHasVar(x.k[0]) and seqHasVar(x.k[1]):
      let base = cstOf(x.k[0], what)
      if cSign(base) < 0:
        var e1: Lx
        if subst:
          e1 = seqWalk(x.k[1], j, period, true, what, dir)
        else:
          var pe = 1'i64
          discard seqWalk(x.k[1], 0, pe, false, what, dir)
          period = lcm(period, pe)
          e1 = seqWalk(x.k[1], 0, pe, true, what, dir)
        let lin = linearIn(e1, what)
        if not lin.ok or not lin.a.isRat:
          cannotWorkOut("a negative number to a power that is not a rational number times n plus a constant, " &
                        "in a limit over the whole numbers")
        if not subst:
          let q = lin.a.ratOf
          if not q.isZero:
            let pn = smallInt(abs(q.num))
            let qd = smallInt(q.den)
            period = lcm(period, 2 * qd div igcd(pn, 2 * qd))
          return x
        let ev = cAdd(cMul(lin.a, cInt(j)), lin.b)
        var whole = false
        var eb: BigInt
        if ev.isRat:
          whole = ev.ratOf.isInt
          if whole: eb = ev.ratOf.num
        else:
          eb = cFloor(ev)
          whole = cSign(cSub(ev, cRat(rb(eb)))) == 0
        if not whole:
          fail("The limit is not defined: " & what & ": over the whole numbers, a number below 0 is raised " &
               "to a power that is not whole at every n = " & resText(j, period) & ".")
        let sign = if floorDivMod(eb, toBig(2)).r.isZero: cOne() else: cInt(-1)
        if cNeg(base).isOne: return lxC(sign)
        let mag = Lx(kind: lxPow, k: @[lxC(cNeg(base)), e1])
        return lx2(lxMul, lxC(sign), mag)
  of lxFloor, lxCeil, lxRound:
    if seqHasVar(x.k[0]):
      let lin = linearIn(x.k[0], what)
      if lin.ok and lin.a.isRat and cSign(lin.a) != 0:
        if not subst:
          period = lcm(period, smallInt(lin.a.ratOf.den))
          return x
        let v = cAdd(cMul(lin.a, cInt(j)), lin.b)
        let h = cRat(rat(toBig(1), toBig(2)))
        let w = case x.kind
          of lxFloor: cRat(rb(cFloor(v)))
          of lxCeil: cNeg(cRat(rb(cFloor(cNeg(v)))))
          else:
            if cSign(lin.a) * dir > 0: cRat(rb(cFloor(cAdd(v, h))))
            else: cNeg(cRat(rb(cFloor(cAdd(cNeg(v), h)))))
        return lx2(lxAdd, lx2(lxMul, lxC(lin.a), lx2(lxSub, Lx(kind: lxVar), lxC(cInt(j)))), lxC(w))
  of lxMod:
    if seqHasVar(x.k[0]) and not seqHasVar(x.k[1]):
      let m = cstOf(x.k[1], what)
      let lin = linearIn(x.k[0], what)
      if lin.ok and m.isRat and m.ratOf.isInt and cSign(m) > 0 and lin.a.isRat and lin.a.ratOf.isInt:
        let mk = smallInt(m.ratOf.num)
        let a = smallInt(lin.a.ratOf.num)
        if not subst:
          period = lcm(period, mk div igcd(a, mk))
          return x
        return lxC(cstOf(Lx(kind: lxMod, k: @[lxC(cAdd(cMul(lin.a, cInt(j)), lin.b)), lxC(m)]), what))
  else: discard
  if not seqHasVar(x): return x
  var y = Lx(kind: x.kind, vi: x.vi, c: x.c, fn: x.fn, rootN: x.rootN)
  for k in x.k: y.k.add seqWalk(k, j, period, subst, what, dir)
  for c in x.conds: y.conds.add seqWalkC(c, j, period, subst, what, dir)
  y

proc seqWalkC(c: Lc; j: int64; period: var int64; subst: bool; what: string; dir: int): Lc =
  if c.isNil: return nil
  case c.kind
  of lcRel: Lc(kind: lcRel, rop: c.rop, l: seqWalk(c.l, j, period, subst, what, dir),
               r: seqWalk(c.r, j, period, subst, what, dir))
  of lcConst: c
  else: Lc(kind: c.kind, a: seqWalkC(c.a, j, period, subst, what, dir),
           b: seqWalkC(c.b, j, period, subst, what, dir),
           truth: c.truth)

proc algebraicPoly(p: Poly): bool

proc algebraicCst(c: Cst): bool =
  if not algebraicPoly(c.p): return false
  for d in c.d:
    if not algebraicPoly(d.s): return false
  true

proc algebraicPoly(p: Poly): bool =
  for t in p:
    for f in t.f:
      case f.a.kind
      of akRoot: discard
      of akBase:
        if not algebraicCst(f.a.arg): return false
      else: return false
  true

proc perfectPower(b: BigInt; k: int): tuple[ok, yes: bool] =
  if bitLen(b) > 160: return (false, false)
  for (_, e) in factorInt(b):
    if e mod k != 0: return (true, false)
  (true, true)

proc irrationalOverPi(a, r: Cst): bool =
  if algebraicCst(a) and cSign(a) != 0: return true
  if r.d.len != 0 or r.p.len != 1: return false
  let t = r.p[0]
  var L = 1
  for f in t.f:
    if f.a.kind != akRoot: return false
    let den = f.ex.den
    if bitLen(den) > 16: return false
    let dv = int(den.toInt64)
    var (g, h) = (L, dv)
    while h != 0: (g, h) = (h, g mod h)
    L = L div g * dv
    if L > 1000: return false
  if L == 1: return false
  var num = pow(abs(t.c.num), L)
  var den = pow(t.c.den, L)
  for f in t.f:
    let e = f.ex * ri(int64(L))
    if not e.isInt or e.sgn < 0 or bitLen(e.num) > 12: return false
    let k = int(e.num.toInt64)
    num = num * pow(f.a.n, k)
  let p1 = perfectPower(num, L)
  let p2 = perfectPower(den, L)
  if not (p1.ok and p2.ok): return false
  not (p1.yes and p2.yes)

proc seqOscRule(s: Side; dir: int): tuple[dne: bool, why: string] =
  let psi = s.osc.arg
  const left = "the sine or cosine left in it has an argument that "
  for t in psi.t:
    if not t.osc.isNil:
      return (false, left & "itself keeps oscillating, and what that does at the whole numbers is not worked out")
  let s0 = psi.t[0].s
  let k = if s0.phi.len > 0: 1 else: scCmp(s0, scT(cInt(-1)))
  if k > 0:
    return (false, left & "grows faster than n, and what that does at the whole numbers is not worked out")
  var dense = false
  var why: string
  if k < 0:
    dense = true
    why = left & "grows without bound more slowly than n, so at the whole numbers it comes near every value " &
          "from -1 to 1 again and again"
  else:
    for t in psi.t[1 .. ^1]:
      if scCmp(t.s, scOne()) > 0:
        return (false, left & "grows as a multiple of n plus a part that grows more slowly, and what that does " &
                "at the whole numbers is not worked out")
    let a = if dir > 0: psi.t[0].c else: cNeg(psi.t[0].c)
    let r = cDiv(a, cPi())
    let aText = "a n + b + (a part going to 0), a = " & $newFloat(cToFloat(a))
    if r.isRat:
      return (false, left & "is " & aText & ", a whole multiple of \\pi, and what the part going to 0 does " &
              "there is not worked out")
    let f = cFloor(r)
    if cSign(cSub(r, cRat(rb(f)))) == 0:
      return (false, left & "is " & aText & ", a whole multiple of \\pi, and what the part going to 0 does " &
              "there is not worked out")
    if irrationalOverPi(a, r):
      dense = true
      why = left & "is " & aText & ", with a/\\pi irrational, so at the whole numbers it comes near every " &
            "value from -1 to 1 again and again"
    else:
      why = left & "is " & aText & ", with a/\\pi not a whole number, so at the whole numbers it keeps " &
            "coming back to values that differ, above and below 0"
  if s.kind == skOsc: return (true, why)
  if dense or s.plain.isZero:
    return (true, why & "; and it grows while it does, with both signs")
  (false, "it grows while it does, and " & left & "is " &
          "a n + b + (a part going to 0) with a/\\pi not proved irrational, so whether it keeps its sign " &
          "at the whole numbers cannot be decided")

proc limitCst(rt: Runtime; n: Node; sc: Scope): tuple[kind: int, c: Cst] =
  let what = writtenOf(n)
  if n.kids.len < 2 or n.kids[1].isNil:
    fail("A limit needs its body right after it, as in \\lim_{x \\to 0} \\frac{\\sin(x)}{x} " &
         "(one that starts with a minus is written (-x)): " & what & ".")
  if n.limVar.len == 0:
    fail("A limit's subscript is its variable, \\to and the point, as in \\lim_{x \\to 0}: " & what & ".")
  let v = n.limVar
  let pt = n.kids[0]
  var pointKind = 0
  var point: Cst
  var p0 = pt
  while p0 != nil and p0.kind == nParens: p0 = p0.kids[0]
  let ptNames = toHashSet([v])
  if p0 != nil and not usesNames(p0, ptNames):
    let pv = numOf(rt.eval(p0, sc))
    if pv.kind == vkFloat and abs(pv.f) == Inf:
      pointKind = (if pv.f > 0: 1 else: -1)
  if pointKind == 0:
    point = cstOf(toLx(rt, pt, sc, LimEnv()), what)
  elif n.side != 0:
    fail("A limit at " & (if pointKind > 0: "inf" else: "-inf") & " has one side only: " & what &
         " (write it with no ^{+} or ^{-}).")
  if n.limSet.len > 0:
    if pointKind == 0:
      fail("A limit over the whole numbers is at \\infty (or -\\infty, over \\mathbb{Z}), as in " &
           "\\lim_{n \\to \\infty, n \\in \\mathbb{W}}; whole numbers come no nearer to a point than 1: " & what & ".")
    if pointKind < 0 and n.limSet != "Z":
      fail("\\mathbb{" & n.limSet & "} has no numbers going to -\\infty: a limit at -\\infty over the whole numbers is over \\mathbb{Z}: " & what & ".")
  let body = toLx(rt, n.kids[1], sc, LimEnv(v: v))
  let savedWork = (workDone, workBudget)
  workDone = 0
  workBudget = 300_000
  defer:
    workDone = savedWork[0]
    workBudget = savedWork[1]
  proc varSer(side: int): Ser =
    if pointKind != 0:
      return sMono(cInt(pointKind), scT(cInt(-1)))
    let t = sMono(cInt(side), scT(cOne()))
    if point.isZero: t else: Ser(t: @[STerm(c: point, s: scOne())] & t.t)
  let hint = if pointKind != 0 and n.limSet.len == 0:
               "a limit over the whole numbers only is written \\lim_{" & v & " \\to " &
               (if pointKind > 0: "\\infty, " & v & " \\in \\mathbb{W}" else: "-\\infty, " & v & " \\in \\mathbb{Z}") & "}"
             else: ""
  let seqDir = if n.limSet.len > 0: pointKind else: 0
  proc one(side: int; body: Lx = body; sj, sp = 0'i64): Side =
    try:
      sideLimit(body, varSer(side), hint, seqDir, sj, sp)
    except LimDomain as e:
      let hint = if n.side == 0 and pointKind == 0:
                   " (\\lim_{" & v & " \\to " & writtenOf(n.kids[0]) & "^{" & (if side > 0: "-" else: "+") &
                   "}} takes the limit from the " & (if side > 0: "left" else: "right") & " only)"
                 else: ""
      fail("The limit is not defined: " & what & ": near the point, " & sideText(pointKind, side) &
           ", there is " & e.msg & hint & ".")
    except LimNotRead as e:
      cannotWorkOut("in a limit, " & e.msg)
    except LimitUndecided as e:
      fail("The limit cannot be decided: " & what & ": " & e.msg & ".")
  proc show(s: Side): string =
    case s.kind
    of skFinite: $newFloat(cToFloat(s.c))
    of skPosInf: "inf"
    of skNegInf: "-inf"
    of skOsc: "oscillating"
    of skOscWide: "oscillating ever more widely"
  proc result1(s: Side; side: int): tuple[kind: int, c: Cst] =
    case s.kind
    of skFinite: (0, s.c)
    of skPosInf: (1, cZero())
    of skNegInf: (-1, cZero())
    of skOsc, skOscWide:
      fail("The limit does not exist: " & what & ": " & sideText(pointKind, side) & " it keeps " &
           (if s.kind == skOsc: "oscillating" else: "oscillating ever more widely") &
           (if hint.len > 0: " (" & hint & ")" else: "") & ".")
  if n.limSet.len > 0:
    var period = 1'i64
    discard seqWalk(body, 0, period, false, what, pointKind)
    var first: Side
    var firstJ = 0'i64
    var j = 0'i64
    while j < period:
      workDone = 0
      var sj: Side
      try:
        sj = one(1, seqWalk(body, j, period, true, what, pointKind), j, period)
      except NeedPeriod as e:
        period = lcm(period, e.period)
        j = 0
        continue
      if sj.kind in {skOsc, skOscWide}:
        let on = if period > 1: ", on n = " & resText(j, period) & "," else: ""
        var rule: tuple[dne: bool, why: string]
        try:
          rule = seqOscRule(sj, pointKind)
        except LimitUndecided as e:
          rule = (false, e.msg)
        if rule.dne:
          fail("The limit does not exist: " & what & ": over the whole numbers" & on & " it keeps oscillating: " &
               rule.why & ".")
        fail("The limit cannot be decided: " & what & ": over the whole numbers" & on &
             " it keeps oscillating as a real number grows, and " & rule.why & ".")
      if j == 0:
        first = sj
        inc j
        continue
      var same = sj.kind == first.kind
      if same and sj.kind == skFinite:
        try:
          same = cEq(sj.c, first.c)
        except LimitUndecided as e:
          fail("The limit cannot be decided: " & what & ": " & e.msg & ".")
      if not same:
        fail("The limit does not exist: " & what & ": over the whole numbers it goes to " & show(first) &
             " on n = " & resText(firstJ, period) & " and to " & show(sj) & " on n = " &
             resText(j, period) & ".")
      inc j
    return result1(first, 1)
  if pointKind != 0: return result1(one(1), 1)
  if n.side != 0: return result1(one(n.side), n.side)
  let r = one(1)
  let l = one(-1)
  if r.kind in {skOsc, skOscWide}: discard result1(r, 1)
  if l.kind in {skOsc, skOscWide}: discard result1(l, -1)
  var same = r.kind == l.kind
  if same and r.kind == skFinite:
    try:
      same = cEq(r.c, l.c)
    except LimitUndecided as e:
      fail("The limit cannot be decided: " & what & ": " & e.msg & ".")
  if not same:
    fail("The limit does not exist: " & what & ": it is " & show(r) & " from the right and " &
         show(l) & " from the left.")
  result1(r, 1)

proc evalLimit(rt: Runtime; n: Node; sc: Scope): Value =
  beginExact()
  defer: endExact()
  try:
    let (k, c) = limitCst(rt, n, sc)
    if k > 0: return newFloat(Inf)
    if k < 0: return newFloat(NegInf)
    newFloat(cToFloat(c))
  except LimitUndecided as e:
    fail("The limit cannot be decided: " & writtenOf(n) & ": " & e.msg & ".")
