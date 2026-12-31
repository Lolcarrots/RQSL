type
  NodeCode* = proc (rt: Runtime; n: Node; sc: Scope): Value {.nimcall.}

proc cgPost*(n: Node; v: Value): Value =
  result = v
  if result != nil and result.kind == vkFloat and result.f != result.f:
    undefinedResult(exprText(n))
  if n.inParens and not n.bracketed: result = asSingle(result)

proc cgNum*(n: Node): Value =
  if n.decimal: newFloat(n.num)
  elif n.ivalOk: newInt(n.ival)
  else: mkInt(parseBigInt(n.bigText))

proc cgSym*(rt: Runtime; n: Node; sc: Scope): Value =
  let c = constantOf(n.sym)
  if c != nil: c else: rt.nameValue(n.sym, sc, false, "", "")

proc cgStyled*(rt: Runtime; n: Node; sc: Scope): Value =
  rt.nameValue("\\" & n.style & "{" & n.sname & "}", sc, true, n.style, n.sname)

proc cgStr*(n: Node): Value =
  if not n.isText and (n.str == anyText or not n.str.startsWith("\\")): newType(n.str) else: newStr(n.str)

proc cgIdentityFor*(other: Value; left: bool): Value = identityFor(other, left)
proc cgRel*(rt: Runtime; op: RelOp; l, r: Value): Value = rt.rel(op, l, r)
proc cgRelAsked*(rt: Runtime; op: RelOp; l, r: Value): Value = rt.relAsked(op, l, r)
proc cgInChoices*(rt: Runtime; n: Node; sc: Scope): Value = rt.inChoices(n, unparen(n.kids[1]), sc)
proc cgPositionIn*(rt: Runtime; n: Node; l, r: Value): Value =
  if r.kind notin {vkList, vkNumSet} and not r.single:
    let p = writtenOf(n.kids[0])
    fail(writtenOf(n) & ": a position is in a list of positions or in a number set, " & p & " \\in \\lbrace 1, 3 \\rbrace or " &
         p & " \\in (2\\mathbb{N}), and this is " & kindText(r) & " (one position is " & p & " = 1).")
  rt.rel(n.rop, l, r)
proc cgRelBare*(rt: Runtime; op: RelOp; l, r: Value): Value = rt.relBare(op, l, r)

proc systemNameOf*(n: Node): string =
  var x = n
  while x != nil and x.kind == nParens: x = x.kids[0]
  if x.isNil: return ""
  case x.kind
  of nSym: x.sym
  of nStyled: "\\" & x.style & "{" & x.sname & "}"
  else: ""

proc cgInSystem*(rt: Runtime; name: string; negated: bool; value: proc (): Value): Value =
  if name.len > 0 and not rt.systems.isNil and name in rt.systems:
    return newBool(not negated)
  let v = value()
  if v.kind == vkToken and "System" in traitStrs(rt.traits, v.tok):
    return newBool(not negated)
  newBool(negated)

proc cgInDescribedAs*(rt: Runtime; x: Value; kw: string; negated: bool): Value =
  let member = x.kind == vkToken and kw in traitStrs(rt.traits, x.tok)
  newBool(if negated: not member else: member)

proc cgInType*(rt: Runtime; x: Value; typeName: string; isText, negated: bool; asked = false; held = false): Value =
  let s = if isText: newStr(typeName) else: newType(typeName)
  let member =
    if x.kind == vkToken: rt.describedIn(x, s)
    elif isText: (held or x.single) and sameValue(unflag(x), s)
    elif asked and typeName notin valueRoles: false
    else: inTypeName(x, typeName)
  newBool(if negated: not member else: member)

proc cgSqrt*(v: Value): Value =
  let x = fOf(v)
  if x < 0.0: notReal("\\sqrt{" & $numOf(v) & "}")
  newFloat(fsqrt(x))

proc cgIndex*(base, idx: Value): Value =
  evalIndex(listView(base), idx)

proc cgAbs*(v: Value): Value =
  if v.isList: fail(absTakes)
  absolute(v)

proc cgCardOverride*(n: Node; sc: Scope): Value =
  let k = n.kids[0]
  if k != nil and k.kind in {nSym, nStyled}:
    return sc.lookup("__card_override_" &
                     (if k.kind == nSym: k.sym else: "\\" & k.style & "{" & k.sname & "}"))
  nil

proc cgCard*(v: Value): Value =
  if v.isMat: newInt(int64(v.items.len) * int64(matColCount(v)))
  elif v.isList: newInt(int64(v.items.len))
  else: newInt(1)

proc cgMatrix*(rows: seq[seq[Value]]): Value = matrixOfRows(rows)
proc cgIdentity*(nv: Value): Value = identityMatrix(nv)

proc cgNormLabel*(n: Node): string =
  let o = n.kids[1]
  if o != nil and o.kind == nStyled and o.style == "mathrm": o.sname else: ""

proc cgNorm*(v: Value; label: string; order: Value): Value = normOf(v, label, order)

proc cgInnerCount*(n: Node) =
  if n.kids.len != 2:
    fail("\\langle .. \\rangle is the inner product of two vectors; got " & $n.kids.len & ".")

proc cgInner*(a, b: Value): Value =
  if not a.isList or not b.isList:
    fail("\\langle a, b \\rangle is the inner product of two lists; got " & listText(a) &
         " and " & listText(b) & ".")
  dotProduct(a, b, "\\langle a, b \\rangle")

proc cgTranspose*(v: Value): Value = transposeOf(v)

proc cgUnsupported*(n: Node) {.noreturn.} =
  cannotUse(if n.kind == nUnsupported: n.what else: writtenOf(n))
proc cgMerge*(n: Node) {.noreturn.} = fail(mergeOutside(writtenOf(n)))

proc cgCall*(rt: Runtime; n: Node; sc: Scope): Value = rt.callFunction(n, sc)
proc cgIterated*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalIterated(n, sc)
proc cgBigLogic*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalBigLogic(n, sc)
proc cgBigFold*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalBigFold(n, sc)
proc cgAccess*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalAccess(n, sc)
proc cgBrace*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalBrace(n, sc)
proc cgBold*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalBold(n, sc)
proc cgGraphSet*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalGraphSet(n, sc)
proc cgLimit*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalLimit(n, sc)
proc cgIntegral*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalIntegral(n, sc)
proc cgPath*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalPath(n, sc)
proc cgNabla*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalNabla(n, sc)
proc cgWhen*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalWhen(n, sc)
proc cgFallback*(rt: Runtime; n: Node; sc: Scope): Value = rt.evalFallback(n, sc)
proc cgTupleMaybe*(rt: Runtime; n: Node; sc: Scope): Value =
  var xs: seq[Value]
  for e in n.kids:
    let v = rt.evalMaybe(e, sc)
    if not isNothing(v): xs.add v
  newList(xs)

proc cgBin*(op: BinOp; opText: string; l, r: Value): Value = evalBin(op, opText, l, r)
proc cgNotBeside*(v: Value) = notBeside(v)
proc cgNeg*(v: Value): Value = negate(v)
proc cgTruth*(v: Value): bool = v.toBool
proc cgNot*(v: Value): Value = newBool(not v.toBool)
proc cgLogic*(op: LogicOp; a, b: Value): Value =
  let bt = b.toBool
  newBool(case op
          of loAnd: a.toBool and bt
          of loOr: a.toBool or bt
          of loXor: a.toBool xor bt)
proc cgBool*(b: bool): Value = newBool(b)
proc cgFrac*(nv, dv: Value): Value = evalBin(boDiv, "\\frac", nv, dv)
proc cgRoot*(iv, xv: Value): Value = nthRoot(iv, xv)
proc cgRound*(kind: NodeKind; v: Value; asInt: bool): Value = roundingOf(kind, v, asInt)
proc cgFact*(v: Value): Value = factorialOf(v)
proc cgBinom*(nv, kv: Value): Value = binomialOf(nv, kv)
proc cgTuple*(xs: sink seq[Value]): Value = newList(xs)
proc cgListView*(v: Value): Value = listView(v)
proc cgOperands*(rt: Runtime; n: Node; sc: Scope): seq[Value] =
  rt.operandValues(n, sc)

template cgEv*(rt: Runtime; k: Node; sc: Scope; c: untyped): Value =
  block:
    let kk {.cursor.} = k
    if kk != nil and kk.code == cast[pointer](c): c(rt, kk, sc) else: rt.eval(kk, sc)

proc codeNum*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgNum(n))
proc codeSym*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgSym(rt, n, sc))
proc codeStyled*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgStyled(rt, n, sc))
proc codeStr*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgStr(n))
proc codeCall*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgCall(rt, n, sc))
proc codeIterated*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgIterated(rt, n, sc))
proc codeBigLogic*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgBigLogic(rt, n, sc))
proc codeBigFold*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgBigFold(rt, n, sc))
proc codeAccess*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgAccess(rt, n, sc))
proc codeBrace*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgBrace(rt, n, sc))
proc codeBold*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgBold(rt, n, sc))
proc codeGraphSet*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgGraphSet(rt, n, sc))
proc codeLimit*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgLimit(rt, n, sc))
proc codeIntegral*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgIntegral(rt, n, sc))
proc codePath*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgPath(rt, n, sc))
proc codeNabla*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgNabla(rt, n, sc))
proc codeWhen*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgPost(n, cgWhen(rt, n, sc))
proc codeFallback*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} =
  cgPost(n, cgFallback(rt, n, sc))
proc codeUnsupported*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgUnsupported(n)
proc codeMerge*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = cgMerge(n)
proc codeTypedAs*(rt: Runtime; n: Node; sc: Scope): Value {.nimcall.} = rt.evalTypedAs(n, sc)

proc sharedCode*(k: NodeKind): string =
  case k
  of nNum: "codeNum"
  of nSym: "codeSym"
  of nStyled: "codeStyled"
  of nStr: "codeStr"
  of nCall: "codeCall"
  of nSum, nProd: "codeIterated"
  of nBigLogic: "codeBigLogic"
  of nBigFold: "codeBigFold"
  of nAccess: "codeAccess"
  of nBrace: "codeBrace"
  of nBold: "codeBold"
  of nGraphSet: "codeGraphSet"
  of nLimit: "codeLimit"
  of nIntegral: "codeIntegral"
  of nPath: "codePath"
  of nNabla: "codeNabla"
  of nWhen: "codeWhen"
  of nFallback: "codeFallback"
  of nEdge, nNodeId, nUnsupported: "codeUnsupported"
  of nMerge: "codeMerge"
  of nTypedAs: "codeTypedAs"
  else: ""

var reportCodeless* = false
