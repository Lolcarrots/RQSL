type
  Ty* = enum
    tyAny = "anything"
    tyInt = "an int"
    tyF64 = "an f64"
    tyNum = "a number"
    tyStr = "a string"
    tyBool = "a truth value"
    tyList = "a list"
    tyGraph = "a graph"
    tyNone = "none"
    tySet = "a number set"
    tyDist = "a distribution"
    tyTemplate = "a template"

  FnSig = object
    params: seq[string]
    paramTypes: seq[string]
    returnType: string

  TypeEnv* = object
    names: Table[string, Ty]
    fns: Table[string, FnSig]
    errors: seq[string]

proc tyOfLabel(label: string): Ty =
  case label
  of "int": tyInt
  of "f64": tyF64
  of "list": tyList
  of "string": tyStr
  of "bool": tyBool
  of "graph": tyGraph
  of "dist": tyDist
  of "template": tyTemplate
  else: tyAny

proc numeric(t: Ty): bool = t in {tyInt, tyF64, tyNum}

proc join(a, b: Ty): Ty =
  if a == b: return a
  if a.numeric and b.numeric: return tyNum
  tyAny

proc fits(t: Ty; label: string): bool =
  let want = tyOfLabel(label)
  if want == tyAny or t == tyAny: return true
  case want
  of tyInt: t in {tyInt, tyNum}
  of tyF64: t.numeric
  else: t == want

proc whyTail(t: Ty; label: string): string = declaredHint(label, t == tyF64, t == tyList)

proc whyNot(t: Ty; label: string): string =
  "it is " & $t & whyTail(t, label)

const builtinF64 = [
  "\\sin", "\\cos", "\\tan", "\\cot", "\\sec", "\\csc", "\\arcsin", "\\arccos", "\\arctan",
  "\\sinh", "\\cosh", "\\tanh", "\\exp", "\\ln", "\\log", "\\lg", "\\Gamma", "\\operatorname{erf}"]

proc isPlaceholderNode(n: Node): bool =
  (n.kind == nStyled and isPlaceholderStyled(n.style, n.sname)) or
    (n.kind == nSym and isFamWord(n.sym, "idx"))

proc canBeList(n: Node): bool =
  if n.isNil: return false
  if n.inParens and not n.bracketed: return true
  if n.kind == nCases:
    for i in 0 .. n.kids.len div 2:
      if canBeList(n.kids[2 * i]): return true
  false

proc fitsNode(n: Node; t: Ty; label: string): bool =
  fits(t, label) or (label == "list" and canBeList(n))

proc infer*(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty

proc inferNumber(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty =
  result = env.infer(n, locals)
  if result == tyBool:
    env.errors.add exprText(unparen(n)) &
      " is true or false, not a number: " & truthNumber & "."
  elif result == tyTemplate:
    env.errors.add exprText(unparen(n)) & " is a template, not a number or a list."
  elif result in {tyStr, tyGraph, tyDist}:
    env.errors.add exprText(unparen(n)) & " is " & $result & ", not a number."

proc inferCall(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty =
  var args: seq[Ty]
  let ofNumbers = n.fname in builtinF64 or n.fname in ["\\min", "\\max", "\\operatorname{mod}", "\\bmod", "\\iota"]
  for a in n.kids: args.add (if ofNumbers and n.fname notin env.fns: env.inferNumber(a, locals) else: env.infer(a, locals))
  if n.power != nil: discard env.infer(n.power, locals)
  if n.base != nil: discard env.infer(n.base, locals)
  if n.times != nil: discard env.infer(n.times, locals)
  let name = n.fname
  let wrong = wrongCount(name, args.len)
  if wrong.len > 0: env.errors.add wrong
  if name in builtinF64 and wrong.len == 0:
    for k, t in args:
      if t == tyList: env.errors.add exprText(unparen(n.kids[k])) & " is a list, and " & name & " takes a number."
  if name == "\\operatorname{concat}":
    for k, t in args:
      if t == tyTemplate:
        env.errors.add templateAsText(concatJoins, exprText(unparen(n.kids[k])))
  if name.startsWith(overListsMark):
    let f0 = name[overListsMark.len .. ^1]
    for k, t in args:
      if not fitsNode(n.kids[k], t, "list"):
        env.errors.add "Argument " & $(k + 1) & " of " & f0 & "\\llparenthesis .. \\rrparenthesis (" &
          exprText(n.kids[k]) & ") is a list, one for each of " & f0 & "'s parameters, but " &
          whyNot(t, "list") & "."
    if f0 in env.fns and f0 notin locals:
      let f = env.fns[f0]
      if args.len != f.params.len:
        env.errors.add f0 & " takes " & $f.params.len & " argument" &
          (if f.params.len == 1: "" else: "s") & "; " & f0 & "\\llparenthesis .. \\rrparenthesis is given " &
          $args.len & " list" & (if args.len == 1: "" else: "s") & "."
    return tyList
  var base = name
  while base.len > 0 and base[^1] == '\'': base.setLen(base.len - 1)
  if base.len < name.len:
    if base in env.fns and base notin locals:
      let f = env.fns[base]
      if args.len != f.params.len:
        env.errors.add base & " takes " & $f.params.len & " argument" &
          (if f.params.len == 1: "" else: "s") & "; its derivative " & base & "^{" & "\\prime".repeat(name.len - base.len) & "} is called with " &
          $args.len & "."
    return tyAny
  if name in env.fns and name notin locals:
    let f = env.fns[name]
    if args.len != f.params.len:
      env.errors.add name & " takes " & $f.params.len & " argument" &
        (if f.params.len == 1: "" else: "s") & "; it is called with " & $args.len & "."
    else:
      for k, t in args:
        let pt = if k < f.paramTypes.len: f.paramTypes[k] else: ""
        if not fitsNode(n.kids[k], t, pt):
          env.errors.add "Argument " & $(k + 1) & " of " & name & " (" & exprText(n.kids[k]) &
            ") is for a parameter declared " & pt & ", but " & whyNot(t, pt) & "."
    result = tyOfLabel(f.returnType)
    if n.power != nil: result = (if result == tyAny: tyAny else: tyNum)
    return
  if name in builtinF64:
    for t in args:
      if t != tyAny and not t.numeric: return tyAny
    return tyF64
  if name in distNames: return tyDist
  if name == "\\Pr": return tyF64
  if name in ["\\operatorname{pdf}", "\\operatorname{cdf}"]: return tyF64
  if name in sampleNames: return (if args.len == 2: tyList else: tyAny)
  if name in statsBuiltins: return tyF64
  case name
  of "\\operatorname{mode}": tyList
  of "\\operatorname{check}": tyList
  of "\\mathds{I}": tyInt
  of "\\chi": tyF64
  of "\\operatorname{concat}": tyStr
  of "\\iota": tyList
  of "\\operatorname{rank}": tyInt
  of "\\det", "\\operatorname{trace}", "\\operatorname{tr}": tyNum
  of "\\operatorname{dim}", "\\dim", "\\operatorname{inv}", "\\operatorname{rref}", "\\ker", "\\operatorname{ker}", "\\operatorname{null}", "\\operatorname{nullspace}", "\\operatorname{im}", "\\operatorname{col}", "\\operatorname{image}", "\\operatorname{colspace}", "\\operatorname{solve}", "\\operatorname{proj}", "\\operatorname{cross}", "\\operatorname{line}", "\\operatorname{plane}", "\\operatorname{diag}": tyList
  of "\\min", "\\max":
    if args.len >= 2:
      var t = args[0]
      for x in args[1 .. ^1]: t = join(t, x)
      if t.numeric: t else: tyAny
    else: tyAny
  of "\\operatorname{mod}", "\\bmod":
    if args.len == 2 and args[0] == tyInt and args[1] == tyInt: tyInt
    elif args.len == 2 and args[0].numeric and args[1].numeric:
      (if tyF64 in args: tyF64 else: tyNum)
    else: tyAny
  else: tyAny

proc inferKind(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty

proc infer*(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty =
  result = env.inferKind(n, locals)
  if not n.isNil and n.bracketed and result notin {tyAny, tyBool}:
    env.errors.add "Square brackets hold a statement, true or false: [" & exprTextBare(n) & "] is " & $result &
      " (a list is written in parentheses, (1, 2, 3))."

proc inferTruth(env: var TypeEnv; n: Node; locals: Table[string, Ty]) =
  let u = unparen(n)
  if u != nil and u.kind == nTuple:
    for k in u.kids: env.inferTruth(k, locals)
    return
  let t = env.infer(n, locals)
  if t notin {tyAny, tyBool}:
    env.errors.add exprText(u) & " is " & $t & ", neither true nor false: \\lor, \\land, \\oplus, \\lnot and a " &
      "condition take statements, as [x > 2] \\lor [x = 1]."

proc inferChoices(env: var TypeEnv; n: Node; locals: Table[string, Ty]) =
  let u = unparen(n)
  if u != nil and u.kind in {nLogic, nNot} and not u.bracketed:
    for k in u.kids: env.inferChoices(k, locals)
  else: discard env.infer(n, locals)

proc inferKind(env: var TypeEnv; n: Node; locals: Table[string, Ty]): Ty =
  if n.isNil: return tyAny
  case n.kind
  of nNum:
    if n.decimal: tyF64 else: tyInt
  of nStr:
    if n.isText: tyStr else: tyAny
  of nSym:
    if n.sym in locals: return locals[n.sym]
    case n.sym
    of "\\pi", "\\infty": return tyF64
    of "\\varnothing": return tyNone
    of "\\emptyset": return tyList
    of "\\top", "\\bot": return tyBool
    else: discard
    if isPlaceholderNode(n): return tyAny
    env.names.getOrDefault(n.sym, tyAny)
  of nStyled:
    let key = "\\" & n.style & "{" & n.sname & "}"
    if key in locals: return locals[key]
    if isPlaceholderNode(n): return tyAny
    if n.style == "mathbb" and n.sname in ["N", "W", "Z", "Q", "R"]: return tySet
    if n.style == "mathrm" and n.sname == "e" and key notin env.names: return tyF64
    env.names.getOrDefault(key, tyAny)
  of nBin:
    let ofSets = n.bop in {boCup, boCap, boUplus, boSetminus, boSqcap}
    let a = if ofSets: env.infer(n.kids[0], locals) else: env.inferNumber(n.kids[0], locals)
    let b = if ofSets: env.infer(n.kids[1], locals) else: env.inferNumber(n.kids[1], locals)
    if ofSets:
      if a == tyGraph and b == tyGraph: return tyGraph
      if n.bop == boSqcap and a.numeric and b.numeric:
        return (if a == tyInt and b == tyInt: tyInt elif tyF64 in [a, b]: tyF64 else: tyNum)
      if a in {tyList, tyAny} and b in {tyList, tyAny} and (a == tyList or b == tyList):
        return tyList
      return tyAny
    if n.beside:
      for k, t in [a, b]:
        if t == tyList:
          env.errors.add exprText(unparen(n.kids[k])) & " is a list, and a list is not multiplied by writing a value " &
            "right next to it: a product with a list is written with \\cdot."
          break
    if not (a.numeric and b.numeric): return tyAny
    case n.bop
    of boDiv: tyF64
    of boCross: tyAny
    of boCup, boCap, boUplus, boSetminus, boSqcap: tyAny
    of boAdd, boSub, boMul, boMod, boOdot, boOtimes, boBoxdot:
      if a == tyInt and b == tyInt: tyInt
      elif a == tyF64 or b == tyF64: tyF64
      else: tyNum
    of boPow:
      if a == tyF64 or b == tyF64: tyF64
      elif a == tyInt and b == tyInt and n.kids[1].kind == nNum and n.kids[1].num >= 0:
        tyInt
      else: tyNum
  of nRel:
    discard env.infer(n.kids[0], locals)
    if n.rop in {roIn, roNotIn}: env.inferChoices(n.kids[1], locals)
    else: discard env.infer(n.kids[1], locals)
    tyBool
  of nLogic, nNot:
    for k in n.kids: env.inferTruth(k, locals)
    tyBool
  of nNeg, nParens:
    let a = if n.kind == nNeg: env.inferNumber(n.kids[0], locals) else: env.infer(n.kids[0], locals)
    if n.kind == nParens: a
    elif a.numeric: a
    else: tyAny
  of nCall: env.inferCall(n, locals)
  of nFrac:
    let a = env.inferNumber(n.kids[0], locals)
    let b = env.inferNumber(n.kids[1], locals)
    if a.numeric and b.numeric: tyF64 else: tyAny
  of nSqrt, nRoot:
    var allNum = true
    for k in n.kids:
      if not env.inferNumber(k, locals).numeric: allNum = false
    if allNum: tyF64 else: tyAny
  of nIndex:
    for k in n.kids: discard env.infer(k, locals)
    tyAny
  of nSum, nProd:
    var inner = locals
    let body = n.kids[^1]
    for k in n.kids[0 ..< n.kids.len - 1]: discard env.infer(k, locals)
    for nm in [n.iterVar, "\\small{" & n.iterVar & "}"]: inner[nm] = tyInt
    let b = env.inferNumber(body, inner)
    if body.isNil: tyInt
    elif b == tyInt: tyInt
    elif b.numeric: tyNum
    else: tyAny
  of nBigLogic:
    var inner = locals
    for k in n.kids[0 ..< n.kids.len - 1]: discard env.infer(k, locals)
    for nm in [n.iterVar, "\\small{" & n.iterVar & "}"]: inner[nm] = tyInt
    env.inferTruth(n.kids[^1], inner)
    tyBool
  of nAbs:
    let a = env.inferNumber(n.kids[0], locals)
    if a == tyList: env.errors.add exprText(n) & ": " & absTakes
    if a.numeric: a else: tyAny
  of nFloor, nCeil, nRound:
    let a = env.inferNumber(n.kids[0], locals)
    if not a.numeric: tyAny
    elif n.asInt: tyInt
    else: a
  of nFact, nBinom:
    for k in n.kids: discard env.inferNumber(k, locals)
    tyInt
  of nCases:
    var t = env.infer(n.kids[^1], locals)
    for i in 0 ..< n.kids.len div 2:
      t = join(t, env.infer(n.kids[2 * i], locals))
      env.inferTruth(n.kids[2 * i + 1], locals)
    t
  of nTuple:
    for k in n.kids: discard env.infer(k, locals)
    if n.inPlaceTemplate: tyTemplate else: tyList
  of nCard:
    discard env.infer(n.kids[0], locals)
    tyInt
  of nCharLen: tyAny
  of nMatrix, nIdentity:
    for k in n.kids: discard env.infer(k, locals)
    tyList
  of nNorm:
    let a = env.infer(n.kids[0], locals)
    discard env.infer(n.kids[1], locals)
    if a notin {tyAny, tyList}: env.errors.add exprText(n) & ": " & normTakes & $a & normList
    tyNum
  of nInner:
    for k in n.kids: discard env.infer(k, locals)
    tyNum
  of nTranspose:
    discard env.infer(n.kids[0], locals)
    tyAny
  of nBigFold:
    var inner = locals
    for k in n.kids[0 ..< n.kids.len - 1]: discard env.infer(k, locals)
    for nm in [n.iterVar, "\\small{" & n.iterVar & "}"]: inner[nm] = tyInt
    let b = env.infer(n.kids[^1], inner)
    if n.foldOp in {boCup, boUplus} and b == tyList: tyList
    elif n.foldOp in {boCap, boSqcap} and b in {tyList, tyGraph}: b
    elif n.foldOp in {boCup, boUplus} and b == tyGraph: tyAny
    else: tyAny
  of nBrace:
    for k in n.slots: discard env.infer(k, locals)
    for g in n.given: env.inferTruth(g, locals)
    tyList
  of nBold, nAccess, nEdge, nNodeId, nUnsupported, nMerge, nTypedAs:
    for k in n.kids: discard env.infer(k, locals)
    tyAny
  of nNabla:
    for k in n.kids: discard env.infer(k, locals)
    case n.nablaOp
    of "grad", "curl": tyList
    of "div": tyF64
    else: tyAny
  of nPath:
    for k in n.kids: discard env.infer(k, locals)
    tyGraph
  of nWhen:
    let c = env.infer(n.kids[0], locals)
    if c notin {tyAny, tyBool}:
      env.errors.add "The condition of " & exprText(n) & ", " & exprText(n.kids[0]) & ", is " & $c &
        ", not true or false."
    env.infer(n.kids[1], locals)
  of nFallback:
    var t = tyAny
    for i, k in n.kids:
      let kt = env.infer(k, locals)
      t = if i == 0: kt elif kt == t: t else: tyAny
    t
  of nGraphSet:
    var edges = n.kids.len > 0
    for k in n.kids:
      if k.isNil or k.kind != nEdge: edges = false
    if edges: tyGraph else: tyGraph
  of nLimit:
    discard env.infer(n.kids[0], locals)
    if n.kids.len > 1 and n.kids[1] != nil and n.limVar.len > 0:
      var inner = locals
      inner[n.limVar] = tyF64
      discard env.infer(n.kids[1], inner)
    tyF64
  of nIntegral:
    for k in 0 ..< n.kids.len - 1: discard env.infer(n.kids[k], locals)
    var inner = locals
    if n.intVar.len > 0: inner[n.intVar] = (if n.intForm == ifLine: tyAny else: tyF64)
    for v in n.intVars:
      if v.len > 0: inner[v] = tyF64
    discard env.infer(n.kids[^1], inner)
    tyF64

proc elemsOfJ(j: JsonNode): seq[JsonNode] =
  if j != nil and j.kind == JArray: j.elems else: @[]

proc repeated(j: JsonNode): JsonNode =
  if j.isNil: return j
  case j.kind
  of JObject:
    if jt(j) == "LogicOp" and jop(j) == "\\forall": return repeated(j{"left"})
    result = newJObject()
    for k, v in j: result[k] = repeated(v)
  of JArray:
    result = newJArray()
    for v in j: result.add repeated(v)
  else: result = j

proc workedOut(st: Stmt): seq[tuple[j: JsonNode, where: string]] =
  var res: seq[tuple[j: JsonNode, where: string]]
  proc hasFinv(j: JsonNode): bool =
    if j.isNil: return false
    case j.kind
    of JObject:
      if jt(j) == "Finv": return true
      for _, x in j:
        if hasFinv(x): return true
    of JArray:
      for x in j:
        if hasFinv(x): return true
    else: discard
    false
  proc parts(j, typed: JsonNode; where: string) =
    var u = j
    while jt(u) == "Parens": u = u{"expr"}
    if jt(u) == "TypedAs": parts(u{"expr"}, u, where)
    elif jt(u) == "Not": parts(u{"expr"}, typed, where)
    elif jt(u) == "LogicOp" and jop(u) != "\\merge":
      parts(u{"left"}, typed, where)
      parts(u{"right"}, typed, where)
    elif jt(u) != "RelOp" or jop(u) notin ["\\in", "\\notin"] or not hasFinv(u{"right"}):
      let part = if typed.isNil: u else: %*{"_type": "TypedAs", "bindings": typed{"bindings"}, "expr": u}
      res.add (%*{"_type": "SquareBracket", "content": part}, where)
  proc claims(j: JsonNode; where: string) =
    if j.isNil: return
    case j.kind
    of JObject:
      if jt(j) == "SquareBracket" and hasFinv(j{"content"}): parts(j{"content"}, nil, where)
      elif jt(j) == "SquareBracket" or jt(j) == "FuncCall" and j{"name"}.getStr != "\\Finv": res.add (j, where)
      elif jt(j) == "RelOp" and jop(j) in ["=", "\\neq", "<", ">", "\\leq", "\\geq", "\\le", "\\ge"]:
        for side in [j{"left"}, j{"right"}]:
          if jt(side) in ["StringLiteral", "Symbol", "StyledVar", "RelOp"]: claims(side, where)
          else: res.add (side, where)
      elif jt(j) == "RelOp" and jop(j) == "\\Rsh":
        res.add (repeated(j{"right"}), "the value of " & extractJsonName(j{"left"}) & " in the evaluator " & st.describe{"name"}.getStr)
      else:
        for _, x in j: claims(x, where)
    of JArray:
      for x in j: claims(x, where)
    else: discard
  case st.kind
  of sSystem:
    for r in elemsOfJ(st.sysJson{"rows"}): res.add (r{"rate"}, "the system " & st.sysName)
  of sDescribe:
    let d = st.describe
    let rows = elemsOfJ(d{"trait"}{"statements"})
    for k, r in rows: claims(r, "the description " & d{"name"}.getStr & ", row " & $(k + 1))
    if rows.len == 0: claims(d{"trait"}, "the description of " & d{"name"}.getStr)
  else: discard
  res

proc typeEnvOf*(prog: Program): TypeEnv =
  for st in prog.stmts & prog.unused:
    case st.kind
    of sVar: result.names[st.name] = tyOfLabel(st.varType)
    of sFunc:
      result.fns[st.fnName] = FnSig(params: st.params, paramTypes: st.paramTypes,
                                    returnType: st.returnType)
    else: discard

proc checkTypes*(prog: Program): seq[string] =
  var env = typeEnvOf(prog)
  let none = initTable[string, Ty]()
  proc check(env: var TypeEnv; st: Stmt; unused: bool) =
    let never = if unused: ", which nothing uses," else: ""
    case st.kind
    of sVar:
      let t = env.infer(st.body, none)
      if st.isTemplate and not (st.body.kind == nTuple and st.body.inPlaceTemplate):
        env.errors.add st.name & never & " is declared template, but its value (" & exprText(st.body) & ") is not " &
            "written as one: " & "a template is \\textrm{..}, text with each of its tokens between $ and $."
      elif not fitsNode(st.body, t, st.varType):
        var shown = exprText(st.body)
        if not st.body.bracketed and st.body.kind notin {nBin, nRel, nTuple}: shown = "(" & shown & ")"
        let what = if shown.len <= 62: " " & shown else: ""
        env.errors.add st.name & never & " is declared " & st.varType & ", but its value" &
          what & " is " & $t & whyTail(t, st.varType) & "."
    of sFunc:
      var locals = initTable[string, Ty]()
      for k, p in st.params:
        let pt = if k < st.paramTypes.len: st.paramTypes[k] else: ""
        locals[p] = tyOfLabel(pt)
      let t = env.infer(st.fnBody, locals)
      if not fitsNode(st.fnBody, t, st.returnType):
        env.errors.add "The result of " & st.fnName & never & " is declared " &
          st.returnType & ", but " & whyNot(t, st.returnType) & "."
    of sOutput:
      for e in st.exprs: discard env.infer(e, none)
    else:
      for (j, where) in workedOut(st): discard env.infer(conv(j), none)
  for st in prog.stmts: check(env, st, false)
  for st in prog.unused: check(env, st, true)
  env.errors

const placeholderStyles = ["small", "underparen", "underbrack", "overbrack", "underbrace"]

proc isBarePlaceholder(nm: string): bool =
  nm.startsWith("idx") and nm[3 .. ^1].allCharsInSet({'0'..'9'})

proc languageName(n: Node): bool =
  case n.kind
  of nSym:
    constantOf(n.sym) != nil or isBarePlaceholder(n.sym)
  of nStyled:
    n.style in placeholderStyles or n.style == "textit" or
      (n.style == "mathbb" and n.sname in ["N", "W", "Z", "Q", "R", "I"]) or
      (n.style == "mathrm" and n.sname in ["e", "i"]) or
      constantOf("\\" & n.style & "{" & n.sname & "}") != nil
  else: false

proc nameOf(n: Node): string =
  if n.kind == nSym: n.sym else: "\\" & n.style & "{" & n.sname & "}"

proc hasPlaceholder(n: Node): bool =
  if n.isNil: return false
  case n.kind
  of nStyled: n.style in placeholderStyles
  of nSym: isBarePlaceholder(n.sym)
  of nAccess: true
  else:
    for k in n.kids:
      if hasPlaceholder(k): return true
    if n.kind == nBrace:
      for g in n.given:
        if hasPlaceholder(g): return true
    false

proc valueNames*(prog: Program): HashSet[string] =
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      case st.kind
      of sVar: result.incl st.name
      of sFunc: result.incl st.fnName
      of sSystem: result.incl st.sysName
      else: discard

const templatePieces = {nStr, nAccess, nIndex, nCall, nCases, nUnsupported}

proc checkNames*(prog: Program): seq[string] =
  var defined = initHashSet[string]()
  var funcs = initHashSet[string]()
  var systems = initHashSet[string]()
  var tokenNames = initHashSet[string]()
  var varKinds = initTable[string, string]()
  var templateNames = initHashSet[string]()
  var namedDescriptions = initHashSet[string]()
  proc addDefs(sts: seq[Stmt]) =
    for st in sts:
      case st.kind
      of sVar:
        defined.incl st.name
        if st.name notin varKinds:
          varKinds[st.name] = if st.varType.len > 0: st.varType else: "f64"
        if st.isTemplate: templateNames.incl st.name
      of sFunc: funcs.incl st.fnName
      of sTokens:
        for nm in st.tokenNames:
          defined.incl nm
          tokenNames.incl nm
      of sDescribe:
        for nm in ownTokens(st.describe):
          defined.incl nm
          tokenNames.incl nm
        if hasOwnName(st.describe):
          defined.incl st.describe{"name"}.getStr
          namedDescriptions.incl st.describe{"name"}.getStr
      of sSystem:
        defined.incl st.sysName
        systems.incl st.sysName
      of sData:
        if st.dataOp.startsWith("read_"):
          let (_, base, ext) = st.dataFile.splitFile
          for nm in [base & ext, base, st.dataFile, st.dataFile.replace(" ", "")]: defined.incl nm
      of sOutput: discard
  addDefs(prog.stmts)
  addDefs(prog.unused)
  var seen = initHashSet[string]()
  var errs: seq[string]
  var limVars = initHashSet[string]()
  proc report(nm, where: string) =
    if isSomeName(nm): return
    var line = ""
    if nm.startsWith("\\operatorname{"):
      let inner = nm["\\operatorname{".len .. ^2]
      line = "There is no function by the name of: " & nm & " (used in " & where & ")"
      if ("\\" & inner) in builtinNames: line.add "; the built-in is written \\" & inner
    else:
      line = "There is nothing by the name of: " & nm & " (used in " & where & ")"
    if (where & "\x00" & nm) in limVars:
      line.add "; it is a limit's variable, a name only in that limit's body"
    if line notin seen:
      seen.incl line
      errs.add line
  proc known(nm: string; locals: HashSet[string]): bool =
    nm in defined or nm in funcs or nm in locals
  proc nameUse(nm: string; locals: HashSet[string]; where: string) =
    if not known(nm, locals): report(nm, where)
    elif nm in funcs and nm notin locals and nm notin defined:
      let line = nm & ", used in " & where & ", is a function: a function is used " &
                 "with its arguments, " & nm & "(..), and is not a value by itself."
      if line notin seen:
        seen.incl line
        errs.add line
  proc templateToken(e: Node; whose: string) =
    if nameOf(e) in tokenNames: return
    let t = nameOf(e)
    let what = if languageName(e): "is not a token: it always has its own meaning"
               elif t in varKinds: "is not a token: it is a definition (" & varKinds[t] & ")"
               elif t in funcs: "is not a token: it is a function"
               elif t in namedDescriptions: "is not a token: it is what a \\colonequals defines"
               else: "is defined nowhere"
    let line = t & ", a token of the template " & whose & ", " & what &
               ": a token is declared in a token: section or described, NAME \\in WHAT (a table's header " &
               "and rows declare none)."
    if line notin seen:
      seen.incl line
      errs.add line
  proc walk(n: Node; locals: HashSet[string]; where: string) =
    if n.isNil: return
    case n.kind
    of nTuple:
      for k in n.kids:
        if n.inPlaceTemplate and k.kind in {nSym, nStyled}: templateToken(k, exprText(n) & " in " & where)
        elif n.inPlaceTemplate and k.kind notin templatePieces:
          let line = exprText(k) & ", in the template " & exprText(n) & " in " & where & ", is neither text nor a " &
            "token: text in a template is written as it is, as the 3 of \\textrm{x3}, and a token is $NAME$."
          if line notin seen:
            seen.incl line
            errs.add line
        else: walk(k, locals, where)
    of nSym, nStyled:
      if not languageName(n): nameUse(nameOf(n), locals, where)
    of nNum, nStr, nUnsupported: discard
    of nCall:
      var f = n.fname
      if f.startsWith(usedWithMark): f = f[usedWithMark.len .. ^1]
      if f.startsWith(overListsMark): f = f[overListsMark.len .. ^1]
      if f in systems:
        for k in n.kids: walk(k, locals, where)
        walk(n.power, locals, where)
        return
      var b = f
      while b.len > 0 and b[^1] == '\'': b.setLen(b.len - 1)
      if b.len < f.len:
        if not (b in funcs or b in locals or b in builtinNames):
          if b in defined:
            let line = b & ", used in " & where & ", is not a function, and a prime is written on a function's name: " &
                       "F^{\\prime}(x) is the derivative of F at x."
            if line notin seen:
              seen.incl line
              errs.add line
          else: report(b, where)
      elif not (f in funcs or f in defined or f in locals or f in builtinNames):
        report(f, where)
      for k in n.kids: walk(k, locals, where)
      walk(n.power, locals, where)
      walk(n.base, locals, where)
      walk(n.times, locals, where)
    of nSum, nProd, nBigLogic, nBigFold:
      let body = n.kids[^1]
      for k in n.kids[0 ..< n.kids.len - 1]: walk(k, locals, where)
      var inner = locals
      inner.incl n.iterVar
      walk(body, inner, where)
    of nAccess:
      walk(n.kids[0], locals, where)
      for st in n.steps:
        walk(st.pos, locals, where)
        walk(st.cons, locals, where)
    of nBrace:
      for k in n.kids: walk(k, locals, where)
      for g in n.given: walk(g, locals, where)
    of nNodeId:
      for k in n.kids: walk(k, locals, where)
    of nNorm:
      walk(n.kids[0], locals, where)
      let o = n.kids[1]
      if not (o != nil and o.kind == nStyled and o.style == "mathrm"):
        walk(o, locals, where)
    of nIntegral:
      for k in 0 ..< n.kids.len - 1: walk(n.kids[k], locals, where)
      var inner = locals
      if n.intVar.len > 0: inner.incl n.intVar
      for v in n.intVars:
        if v.len > 0: inner.incl v
      walk(n.kids[^1], inner, where)
    of nLimit:
      walk(n.kids[0], locals, where)
      if n.kids.len < 2 or n.kids[1].isNil: return
      var inner = locals
      if n.limVar.len > 0:
        inner.incl n.limVar
        limVars.incl where & "\x00" & n.limVar
      walk(n.kids[1], inner, where)
    of nBin:
      let l = n.kids[0]
      if l != nil and l.kind == nUnsupported and
         (l.what == "the construct BigOp" or l.what.startsWith("the big operator")): return
      for k in n.kids: walk(k, locals, where)
    else:
      for k in n.kids: walk(k, locals, where)
  let none = initHashSet[string]()
  var outputNo = 0
  proc checkStmt(st: Stmt; unused: bool) =
    let never = if unused: ", which nothing uses" else: ""
    case st.kind
    of sVar:
      if st.isTemplate:
        if st.body != nil and st.body.kind == nTuple:
          for e in st.body.kids:
            if e != nil and e.kind notin {nStr, nStyled, nSym}: walk(e, none, st.name & never)
            elif e != nil and e.kind in {nStyled, nSym}: templateToken(e, st.name & never)
      else:
        walk(st.body, none, st.name & never)
    of sFunc:
      var locals = initHashSet[string]()
      for p in st.params: locals.incl p
      walk(st.fnBody, locals, "the function " & st.fnName & never)
    of sOutput:
      for e in st.exprs:
        inc outputNo
        walk(e, none, "output " & $outputNo)
    of sData:
      if st.dataOp.startsWith("write_"):
        nameUse(st.dataName, none, "the file write to " & st.dataFile)
    of sSystem:
      let where = "the system " & st.sysName
      for h in elemsOfJ(st.sysJson{"header"}):
        let l = h{"labels"}
        if l != nil and l.kind == JObject: walk(conv(l), none, where)
      for r in elemsOfJ(st.sysJson{"rows"}):
        for key in ["target", "rate"]:
          let x = r{key}
          if x != nil and x.kind == JObject: walk(conv(x), none, where)
    of sDescribe:
      let dname = st.describe{"name"}.getStr
      var header = initHashSet[string]()
      for p in elemsOfJ(st.describe{"params"}):
        header.incl p.getStr
        if not st.describe{"evaluator"}.getBool and not known(p.getStr, none):
          errs.add p.getStr & ", in the header of " & dname & never & ", is defined nowhere: a header lists names " &
            "that are declared in a token: section, described (NAME \\in WHAT) or defined."
      proc jname(j: JsonNode): string =
        if j.isNil or j.kind != JObject: return ""
        case j{"_type"}.getStr
        of "StyledVar": "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
        of "Symbol": j{"name"}.getStr
        of "Parens": jname(j{"expr"})
        else: ""
      proc bad(line: string) =
        if line notin seen:
          seen.incl line
          errs.add line
      proc whatSide(r: JsonNode; op: string; rule: JsonNode; bound: HashSet[string]) =
        if r.isNil: return
        case r.kind
        of JObject:
          let ty = r{"_type"}.getStr
          if unsharedForm(r).ok: return
          if ty in ["StyledVar", "Symbol"]:
            let n = conv(r)
            if n != nil and n.kind in {nSym, nStyled} and not languageName(n) and
               not known(nameOf(n), bound):
              bad(nameOf(n) & ", named in a rule of the description of " & dname & never &
                  ", is defined nowhere: no definition, function, token, description or " &
                  "template has that name.")
            return
          if ty == "BinOp" and r{"left"} != nil and r{"left"}{"_type"}.getStr == "BigOp":
            let big = r{"left"}
            whatSide(big{"lower"}, op, rule, bound)
            whatSide(big{"upper"}, op, rule, bound)
            var inner = bound
            let v = conv(big{"index_var"})
            if v != nil and v.kind in {nSym, nStyled}: inner.incl nameOf(v)
            whatSide(r{"right"}, op, rule, inner)
            return
          if ty == "Tuple" and r{"template"}.getBool:
            walk(conv(r), bound, "the description of " & dname & never)
            return
          if ty in ["IndexAccess", "NodeAccess", "EdgeAccess", "WeightAccess", "MultiAccess",
                    "SpawnAccess"]:
            whatSide(r{"base"}, op, rule, bound)
            return
          for _, v in r.pairs: whatSide(v, op, rule, bound)
        of JArray:
          for v in r.elems: whatSide(v, op, rule, bound)
        else: discard
      var acts = header
      for row in elemsOfJ(st.describe{"trait"}{"statements"}):
        if jt(row) == "RelOp" and jop(row) in ["\\Rsh", "\\Mapsto"]: acts.incl jname(row{"left"})
      proc rules(j: JsonNode) =
        if j.isNil: return
        case j.kind
        of JObject:
          if j{"_type"}.getStr == "RelOp" and j{"op"}.getStr in ["\\in", "\\notin"]:
            whatSide(j{"right"}, j{"op"}.getStr, j, header)
          if j{"_type"}.getStr == "RelOp" and j{"op"}.getStr == "\\Mapsto":
            let t = jname(j{"right"})
            if t.len > 0 and t notin templateNames:
              let what = if t in varKinds: "is defined as " & varKinds[t] & ", not as a template"
                         elif t in funcs: "is a function, not a template"
                         elif t in defined: "is a token or a description, not a template"
                         else: "is defined nowhere: no definition has that name"
              let line = t & ", the template of a rule in the description of " & dname & never & ", " &
                         what & " (a rule's template is a definition holding text and tokens, as " &
                         "NAME = \\textrm{..})."
              if line notin seen:
                seen.incl line
                errs.add line
          for _, v in j.pairs: rules(v)
        of JArray:
          for v in j.elems: rules(v)
        else: discard
      rules(st.describe{"trait"})
      for (j, where) in workedOut(st): walk(conv(j), acts, where)

    of sTokens: discard
  for st in prog.stmts: checkStmt(st, false)
  for st in prog.unused: checkStmt(st, true)
  errs
