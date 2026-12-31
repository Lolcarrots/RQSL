const valueKinds = {nNum, nBin, nNeg, nFrac, nSqrt, nRoot, nSum, nProd, nMatrix, nIdentity, nNorm, nInner, nTranspose, nAbs,
                    nFloor, nCeil, nRound, nFact, nBinom, nTuple, nCard, nCharLen, nLimit, nIntegral, nNabla}

proc inverseName(name: string): string =
  case name
  of "\\sin": "\\arcsin"
  of "\\cos": "\\arccos"
  of "\\tan": "\\arctan"
  else: ""

const mergeReason = "\\merge only says what a token may be, in a description: on the right " &
  "of \\in or \\notin, alone or joined with \\land, \\lor, \\oplus, \\lnot, another \\merge " &
  "or a big operator (X \\in A \\merge B: A and B joined into one text, either one first). It " &
  "is not an operation on values, so it is not part of any other expression."

proc mergeOutside(text: string): string =
  text & ": " & mergeReason

proc bigOpName(n: Node): string =
  case n.kind
  of nSum: "\\sum"
  of nBigFold: foldName(n.foldOp)
  of nBigLogic:
    case n.bigLop
    of loOr: "\\bigvee"
    of loAnd: "\\bigwedge"
    of loXor: "\\bigoplus"
  else: "\\prod"

proc bigOpHead(n: Node): string =
  result = bigOpName(n) & "_{" & n.iterVar & "=" & writtenOf(n.kids[0]) & "}"
  if n.kids[1] != nil: result.add "^{" & writtenOf(n.kids[1]) & "}"

proc powerOnNameProblem(n: Node): string =
  let name = n.fname
  var call = n.fname
  if n.base != nil: call.add "_{" & writtenOf(n.base) & "}"
  var args: seq[string]
  for k in n.kids: args.add writtenOf(k)
  call.add "(" & args.join(", ") & ")"
  let p = n.power
  let ptext = writtenOf(p)
  if name == "\\chi":
    if p.kind == nNum and not p.decimal and p.num == 2.0: return ""
    return "\\chi is written \\chi^{2}(O, E), the chi-squared statistic of the observed counts O " &
           "and the expected E (or \\operatorname{chisq}(O, E)); " & ptext & " is not its 2."
  if name notin powerOnName:
    return "a power written on " & name & "'s name may be read as a power of its value, (" & call &
           ")^{" & ptext & "}, or as " & name & " applied again; only \\sin, \\cos, \\tan, \\cot, " &
           "\\sec, \\csc, \\sinh, \\cosh, \\tanh, \\ln, \\log and \\lg take one (\\sin^{2}(x) " &
           "is (\\sin(x))^{2}). Write the one meant with parentheses: (" & call & ")^{" & ptext & "}" &
           (if args.len == 1 and ptext == "2": " or " & name & "(" & call & ")" else: "") & "."
  var v = 0.0
  var known = false
  if p.kind == nNum:
    known = true
    v = if p.bigText.len > 0: Inf else: p.num
  elif p.kind == nNeg and p.kids[0] != nil and p.kids[0].kind == nNum:
    known = true
    v = if p.kids[0].bigText.len > 0: -Inf else: -p.kids[0].num
  if not known: return ""
  let whole = v == trunc(v) or abs(v) == Inf
  if whole and v == -1:
    let inv = inverseName(name)
    let invCall = inv & "(" & args.join(", ") & ")"
    return "a power of -1 written on " & name & "'s name may be read as (" & call & ")^{-1} or as " &
           (if inv.len > 0: invCall else: "the inverse function of " & name) &
           ". Write the one meant" &
           (if inv.len > 0: ": (" & call & ")^{-1} or " & invCall & "." else: ": (" & call & ")^{-1}.")
  if whole and v >= 1: return ""
  notACount(name, ptext & " is not one", call, ptext)

const charCountUse = "in a description, \\textsf{CharCount} is a count of characters, compared with " &
  "numbers, as X \\in (\\textsf{CharCount} < 4) or X \\in (1 < \\textsf{CharCount} \\leq 3)."

proc statementAsValue(shown: string): string =
  "this is a statement, true or false. As a value a statement is written in square brackets, [" & shown &
    "]; without them it is a condition, which goes after \\mid in \\lbrace .. \\rbrace, after \\operatorname{if}, or in a position."

proc checkSyntax*(prog: Program): seq[string] =
  var errs: seq[string]
  var seen = initHashSet[string]()
  var funcNames = initHashSet[string]()
  let values = valueNames(prog)
  var funcStmts = initTable[string, Stmt]()
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sFunc:
        funcNames.incl st.fnName
        funcStmts[st.fnName] = st
  proc add(line: string) =
    if line notin seen:
      seen.incl line
      errs.add line
  var inRow, inSystem = false
  var tableOf = initTable[string, JsonNode]()
  var madeWithColon = initTable[string, string]()
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sSystem: madeWithColon[st.sysName] = "a system"
      if st.kind != sDescribe or not hasOwnName(st.describe): continue
      let name = st.describe{"name"}.getStr
      madeWithColon[name] = describedAs(st.describe)
      if isTable(st.describe): tableOf[name] = st.describe
  var distributions = distNames.toHashSet
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sVar and st.varType == "dist": distributions.incl st.name
      elif st.kind == sFunc and st.returnType == "dist": distributions.incl st.fnName
  proc distributionsIn(n: Node): seq[Node] =
    let u = unparen(n)
    if u.isNil: return
    if u.kind in {nLogic, nNot, nMerge}:
      for k in u.kids: result.add distributionsIn(k)
    elif (if u.kind == nCall: u.fname else: nodeName(u)) in distributions: result.add u
  var lenTokens = initHashSet[string]()
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sTokens:
        for t in st.tokenNames: lenTokens.incl t
      elif st.kind == sDescribe:
        for t in ownTokens(st.describe): lenTokens.incl t
  var fnBodies = initTable[string, Node]()
  var defBodies = initTable[string, Node]()
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sFunc: fnBodies[st.fnName] = st.fnBody
      elif st.kind == sVar and st.body != nil: defBodies[st.name] = st.body
  proc orderedUse(root: Node; via: string; seenNames: var HashSet[string]): string =
    if root.isNil: return ""
    case root.kind
    of nCall:
      let f = root.fname
      if f in sampleNames: return "draw random numbers (\\operatorname{sample}" & via & ")"
      if f.startsWith(usedWithMark):
        return "test what has been called (" & f[usedWithMark.len .. ^1] & " \\triangleright .." & via & ")"
      if f in watchedFuncs:
        return "call " & f & ", which a \\triangleright test names (its calls are counted in order" & via & ")"
      let g = if f.startsWith(overListsMark): f[overListsMark.len .. ^1] else: f
      if g in fnBodies and ("f " & g) notin seenNames:
        seenNames.incl "f " & g
        let r = orderedUse(fnBodies[g], ", in " & g & via, seenNames)
        if r.len > 0: return r
    else: discard
    for k in kidsOf(root):
      let r = orderedUse(k, via, seenNames)
      if r.len > 0: return r
    ""
  proc overListsProblem(n: Node; where: string) =
    let f = n.fname[overListsMark.len .. ^1]
    var why = ""
    var seenNames = initHashSet[string]()
    if f in sampleNames: why = "draw random numbers (\\operatorname{sample})"
    elif f in watchedFuncs: why = "be a function a \\triangleright test names (its calls are counted in order)"
    elif f in fnBodies:
      seenNames.incl "f " & f
      why = orderedUse(fnBodies[f], ", in " & f, seenNames)
    if why.len > 0:
      add(writtenOf(n) & ", in " & where & ": each element's call is worked out on its own, so " & f &
          " may not " & why & "." &
          (if why.startsWith("draw"): " Random numbers are drawn first, as a list, and given to " & f &
             " as one of its lists." else: ""))
  proc opText(n: Node): string =
    " " & n.bopText.replace("*", "\\cdot") & " "
  proc written(b: Node): bool =
    b.inParens or b.kind in {nParens, nTuple}
  proc bare(b: Node): string =
    if b.kind == nParens: writtenOf(b.kids[0])
    elif b.inParens and b.kind != nTuple: writtenBare(b)
    else: writtenOf(b)
  proc bodyRule(n, b: Node; what, op, head, after, where: string) =
    let text = writtenOf(n)
    if after.len == 0:
      if not written(b):
        add(text & ", in " & where & ": a " & op & "'s body is written in parentheses right after " &
            "it, so where it ends is plain: " & head & " (" & bare(b) & ").")
      return
    let logicAfter = after.startsWith(" \\land ") or after.startsWith(" \\lor ") or
                     after.startsWith(" \\oplus ")
    let core = if b.kind == nParens: b.kids[0] else: b
    let inner = if logicAfter and core.kind in {nRel, nLogic}: writtenOf(b) else: bare(b)
    add(text & after & ", in " & where & ": where the " & what & "'s body ends is not clear: what " &
        "follows it (" & after.strip & ") may be read as part of its body or as coming after the " &
        what & ". A " & op & "'s body is written in parentheses right after it, and a " & op &
        " followed by more is in parentheses itself: " & head & " (" & inner & after & ") or (" &
        head & " (" & bare(b) & "))" & after & ".")
  var bigVars: seq[string]
  proc positionProblem(acc: Node; pos: Node; lit: int64; bare: bool; fam: string; where: string): string =
    let w = "\\" & styleOfFam(fam)
    let ph = w & "{" & fam & "2}"
    var p = pos
    while p != nil and p.kind == nParens: p = p.kids[0]
    var shown = if pos.isNil: $lit else: writtenOf(pos)
    var isLit = p.isNil or p.kind == nNum or (p.kind == nNeg and p.kids[0].kind == nNum)
    if shown.startsWith("\\small{number(") and shown.endsWith(")}"):
      isLit = true
      shown = shown["\\small{number(".len .. ^3]
    var numeric = isLit
    var num = float64(lit)
    if p != nil and p.kind == nNum: num = p.num
    elif p != nil and p.kind == nNeg and p.kids[0].kind == nNum: num = -p.kids[0].num
    elif p != nil and p.kind == nSym:
      try:
        num = parseFloat(p.sym)
        numeric = true
      except ValueError: discard
    elif isLit and shown.len > 0 and pos != nil:
      try: num = parseFloat(shown)
      except ValueError: discard
    let noPlace = numeric and (num != ffloor(num) or num < 1)
    let isBig = p != nil and ((p.kind == nSym and p.sym in bigVars) or
                              (p.kind == nStyled and ("\\" & p.style & "{" & p.sname & "}") in bigVars))
    proc stepText(st: Step): string =
      if st.range:
        var rs: seq[string]
        for r in st.pos.kids:
          rs.add "\\llbracket " & writtenOf(r.kids[0]) & ", " & writtenOf(r.kids[1]) & " \\rrbracket"
        return "\\" & styleOfFam(st.fam) & "{" &
          (if st.runs: "\\bold{[}" & rs.join(", ") & "\\bold{]}" else: rs.join(", ")) & "}"
      let t = if st.name.len > 0: st.name
              elif st.pos.isNil: $st.lit
              else: writtenOf(st.pos)
      if st.cons != nil: "(" & writtenOf(st.cons) & ")"
      elif st.bare or t.startsWith("\\small{"): t
      else: "\\" & styleOfFam(st.fam) & "{" & t & "}"
    var written = writtenOf(acc.kids[0]) & "_{"
    if acc.kind == nIndex:
      written.add (if bare: shown else: w & "{" & shown & "}")
    else:
      for k, st in acc.steps: written.add (if k > 0: ", " else: "") & stepText(st)
    written.add "}"
    if noPlace: return written & ", in " & where & ": " & notPosition(w & "{" & shown & "}", styleOfFam(fam))
    if bare:
      result = written & ", in " & where & ": a subscript written bare is not a position or part of a name (a name that shows a subscript is " &
        "written whole, \\mathrm{x_{1}}). A position is written in its wrapper (a list's in " &
        "\\small, a graph's in \\underparen, \\underbrack or \\overbrack): "
      if isLit: result.add w & "{" & shown & "}."
      elif isBig: result.add w & "{" & shown & "}, a big operator's variable."
      else: result.add "a position worked out from a value is given to a placeholder, " &
        ph & " = " & shown & "."
    elif not (isLit or isBig):
      result = written & ", in " & where & ": " & w & "{" & shown & "} is not a position: in " &
        w & " is a number, a placeholder or the variable of a big operator around it; a " &
        "position worked out from a value is given to a placeholder, " & ph & " = " & shown & "."
  proc someStep(st: Step): bool = st.pos != nil and st.pos.kind == nSym and isSomeName(st.pos.sym)
  proc ownSome(n: Node): bool =
    case n.kind
    of nStyled: isSomeName(n.sname)
    of nIndex: n.kids[1].kind == nSym and isSomeName(n.kids[1].sym)
    of nAccess: n.steps.anyIt(someStep(it))
    else: false
  var memberBrace = false
  proc someUse(n: Node; where: string; ok = false) =
    if n.isNil: return
    if ownSome(n):
      if memberBrace and not ok:
        add(writtenOf(n) & ", in " & where & ": a brace is the whole list it makes, and \\bullet is written " &
            "outside it: \\lbrace .. \\rbrace_{\\small{\\bullet}} is one or more of its elements.")
      elif n.kind == nStyled or not ok:
        add(writtenOf(n) & ", in " & where & ": \\bullet as a position is one or more of a list's elements, " &
            "or of a graph's nodes, edges or weights, and says what something may be: it is written after " &
            "\\in or \\notin, X \\in LIST_{\\small{\\bullet}}. The whole list is LIST_{\\small{idx}}.")
      elif n.kind == nAccess and n.steps.anyIt(it.name.len > 0):
        add(writtenOf(n) & ", in " & where & ": the positions in one subscript make one list, so a named " &
            "placeholder beside \\bullet would be another \\bullet: write each as one, \\small{\\bullet} and " &
            "\\small{\\bullet2}, or put \\bullet outside, \\lbrace .. \\rbrace_{\\small{\\bullet}}.")
      if n.kids.len > 0: someUse(n.kids[0], where, ok)
      return
    if n.kind notin {nTuple, nParens, nCall, nCases, nBrace, nIntegral, nMatrix, nGraphSet, nEdge, nNodeId, nUnsupported} or
       n.kind == nCall and n.fname in builtinNames:
      let takesTable = n.kind == nCall and n.fname in ["\\operatorname{check}", "\\operatorname{eval}", "\\operatorname{evalrec}"]
      for i, k in n.kids:
        if k.isNil or takesTable and i == 0: continue
        let name = nodeName(unparen(k))
        if name in madeWithColon and name notin lenTokens and
           not (n.kind == nRel and n.rop in {roIn, roNotIn, roNi} and (name in tableOf or madeWithColon[name] == "a system")):
          add(writtenOf(n) & ", in " & where & ": " & name & " is " & madeWithColon[name] & ", which is no token and " &
              "has no value, so nothing is worked out or compared with it.")
    case n.kind
    of nUnsupported:
      if n.what == bigSubscript: add(n.refusal.strip(leading = false, chars = {'.'}) & " (in " & where & ").")
    of nRel:
      let member = n.rop in {roIn, roNotIn}
      let whole = nodeName(unparen(n.kids[if n.rop == roNi: 0 else: 1]))
      if (member or n.rop == roNi) and whole in tableOf:
        add(writtenOf(n) & ", in " & where & ": " & whole & " is " & madeWithColon[whole] & ", " &
            (if madeWithColon[whole] == "an evaluator": "which holds rules and no values, so nothing is in it."
             else: "which holds statements and no values, so nothing is in it. Whether values make its rows true is " &
                   "\\operatorname{check}(" & whole & ", (a, b))."))
      if member or n.rop == roNi:
        for d in distributionsIn(n.kids[if n.rop == roNi: 0 else: 1]):
          add(writtenOf(n) & ", in " & where & ": " & writtenOf(d) & " is a distribution, and nothing is in one: " &
              "a token is given its distribution with \\sim, as in NAME \\sim \\mathcal{N}(0, 1).")
      for i, k in n.kids:
        var x = k
        while x != nil and x.kind == nParens: x = x.kids[0]
        someUse(k, where, (member and i == 1) or (ok and not member and x != nil and x.kind in {nCard, nRel}))
    of nParens, nNot, nLogic, nMerge, nCard:
      for k in n.kids: someUse(k, where, ok)
    of nBin, nBigLogic, nBigFold:
      for i, k in n.kids: someUse(k, where, ok and i == n.kids.high)
    of nBrace:
      let was = memberBrace
      memberBrace = was or ok
      for k in kidsOf(n): someUse(k, where)
      memberBrace = was
    else:
      for k in kidsOf(n): someUse(k, where)
  proc accessChecks(n: Node; where: string) =
    if ownSome(n) and (n.kind != nAccess or n.steps.allIt(it.fam != "spawn")): return
    case n.kind
    of nIndex:
      if n.kids.len > 1 and n.kids[1] != nil and n.kids[1].kind == nStr:
        add(writtenOf(n) & ", in " & where & ": a subscript does not name anything: " &
            writtenOf(n.kids[1]) & " is not a position (a list's positions are numbers, " &
            "LIST_{\\small{2}}; a graph's are \\underparen, \\underbrack and \\overbrack; a system's spawns are \\underbrace).")
      elif n.kids.len > 1:
        let bad = positionProblem(n, n.kids[1], 0, n.bareSub, "idx", where)
        if bad.len > 0: add(bad)
    of nAccess:
      for st in n.steps:
        if st.pos != nil and st.pos.kind == nStr:
          add(writtenOf(n) & ", in " & where & ": a subscript does not name anything: " &
              writtenOf(st.pos) & " is not a position.")
          break
      for st in n.steps:
        if st.fam == "spawn" and not inSystem:
          add(writtenOf(n) & ", in " & where & ": \\underbrace{..} is a spawn of an originator " &
              "token, in a system's rows; a list's position is \\small{..}.")
          break
      for st in n.steps:
        if not st.range: continue
        var bad = ""
        var known: seq[(int, int)]
        for r in st.pos.kids:
          var ends: seq[int]
          for e in r.kids:
            if bad.len > 0: break
            if phNames(e).len > 0:
              bad = writtenOf(e) & " has a placeholder, and a run of positions' ends are values without one."
              break
            var q = e
            while q != nil and q.kind == nParens: q = q.kids[0]
            if q != nil and (q.kind == nNum or q.kind == nNeg and q.kids[0] != nil and q.kids[0].kind == nNum):
              if q.kind == nNeg or q.num != ffloor(q.num) or q.num < 1 or q.num > 9.0e18:
                bad = notPosition(writtenOf(e), styleOfFam(st.fam))
              else: ends.add int(q.num)
          if ends.len == 2: known.add (ends[0], ends[1])
        if bad.len == 0: bad = runsProblem(known)
        if bad.len > 0:
          add(writtenOf(n) & ", in " & where & ": " & bad)
          break
      for st in n.steps:
        if st.range: continue
        if st.fam in ["idx", "node", "edge", "weight"] and st.name.len == 0 and
           not st.positions and (st.pos.isNil or st.pos.kind != nStr):
          let bad = positionProblem(n, st.pos, st.lit, st.bare, st.fam, where)
          if bad.len > 0:
            add(bad)
            break
    else: discard
  proc positionsIn(n: Node; where: string) =
    if n.isNil: return
    accessChecks(n, where)
    case n.kind
    of nSum, nProd, nBigLogic, nBigFold:
      if n.kids.len == 0: return
      for k in n.kids[0 ..< n.kids.len - 1]: positionsIn(k, where)
      bigVars.add n.iterVar
      positionsIn(n.kids[^1], where)
      discard bigVars.pop()
    of nAccess:
      for k in n.kids: positionsIn(k, where)
      for st in n.steps:
        positionsIn(st.pos, where)
        positionsIn(st.cons, where)
    of nBrace:
      for k in n.kids: positionsIn(k, where)
      for g in n.given: positionsIn(g, where)
    of nCall:
      for k in n.kids: positionsIn(k, where)
      positionsIn(n.power, where)
      positionsIn(n.base, where)
      positionsIn(n.times, where)
    else:
      for k in n.kids: positionsIn(k, where)
  proc walk(n: Node; after: string; where: string) =
    if n.isNil: return
    let after = if n.inParens: "" else: after
    if n.kind == nCharLen:
      let k = n.kids[0]
      let nm = case k.kind
               of nStyled: "\\" & k.style & "{" & k.sname & "}"
               of nSym: k.sym
               else: ""
      if nm notin lenTokens: add(writtenOf(n) & ", in " & where & ": " & lenUse)
    case n.kind
    of nLimit:
      walk(n.kids[0], "", where)
      let head = limitHead(n)
      if n.limVar.len == 0:
        add("\\lim" & (if n.kids[0] != nil: "_{.. \\to " & writtenOf(n.kids[0]) & "}" else: "") &
            ", in " & where & ": a limit's subscript is its variable, \\to and the point, as in " &
            "\\lim_{x \\to 0} (over the whole numbers, \\lim_{n \\to \\infty, n \\in \\mathbb{W}}).")
        return
      if n.kids.len < 2 or n.kids[1].isNil:
        add(head & ", in " & where & ", has no body after it: a limit's body is written in " &
            "parentheses right after it, as in \\lim_{x \\to 0} (\\frac{\\sin(x)}{x}).")
        return
      bodyRule(n, n.kids[1], "limit", "\\lim", head, after, where)
      walk(n.kids[1], "", where)
    of nBin:
      if n.listBeside.len > 0:
        var g = n.kids[1]
        while g != nil and g.kind != nTuple and g.kids.len > 0: g = g.kids[0]
        let items = if g != nil and g.kind == nTuple: g.kids else: @[]
        let shown = n.listBeside & "(" & (block:
          var a: seq[string]
          for k in items: a.add writtenOf(k)
          a.join(", ")) & ")"
        if items.len == 0:
          add(shown & ", in " & where & ": " & n.listBeside & " is not a function, so this is no " &
              "call, and () holds no value to multiply it by.")
        else:
          add(shown & ", in " & where & ": " & n.listBeside & " is not a function, so this is " &
              n.listBeside & " written right next to a list: a list is scaled with \\cdot.")
      if n.bop == boPow:
        walk(n.kids[0], "", where)
        walk(n.kids[1], "", where)
      else:
        walk(n.kids[0], opText(n) & writtenOf(n.kids[1]), where)
        walk(n.kids[1], after, where)
    of nNeg:
      walk(n.kids[0], after, where)
    of nMerge:
      add(writtenOf(n) & ", in " & where & ": " & mergeReason)
    of nTypedAs:
      if inRow: walk(n.kids[0], after, where)
      else: add(writtenOf(n) & ", in " & where & ": \\left. .. \\right|_{NAME \\colon \\textsf{ROLE}} " &
                "reads a name of a description's header with a role, in that description's rows only.")
    of nLogic:
      walk(n.kids[0], " " & $n.lop & " " & writtenOf(n.kids[1]), where)
      walk(n.kids[1], after, where)
    of nSum, nProd, nBigLogic, nBigFold:
      for k in n.kids[0 ..< n.kids.len - 1]: walk(k, "", where)
      let what = case n.kind
                 of nSum: "sum"
                 of nProd: "product"
                 else: "big operator"
      let head = bigOpHead(n)
      let op = bigOpName(n)
      if n.kids[^1].isNil:
        let example = if n.kind == nBigLogic: " (i > 1)"
                      elif n.kind == nBigFold: " (LIST_{\\small{i}})"
                      else: " (i^{2})"
        add(head & ", in " & where & ", has no body after it: a " & op & "'s body is written in " &
            "parentheses right after it, as in " & op & "_{i=1}^{3}" & example & ".")
        return
      bodyRule(n, n.kids[^1], what, op, head, after, where)
      bigVars.add n.iterVar
      walk(n.kids[^1], "", where)
      discard bigVars.pop()
    of nCall:
      if n.fname.startsWith(overListsMark): overListsProblem(n, where)
      if n.times != nil:
        let g = if n.fname.startsWith(overListsMark): n.fname[overListsMark.len .. ^1] else: n.fname
        let head = writtenOf(n) & ", in " & where & ": "
        if g notin funcStmts:
          add(head & "f^{\\circ n} applies a function the program defines n times; " & g &
              " is " & (if g in builtinNames: "built in" else: "no such function") & ".")
        else:
          let st = funcStmts[g]
          if st.params.len != 1:
            add(head & "a function applied n times is given its own result, one value, so it " &
                "takes one input; " & g & " takes " & $st.params.len & ".")
          elif n.kids.len != 1:
            add(head & g & "^{\\circ n} is given one input, as " & g & " is; here it is given " &
                $n.kids.len & ".")
          else:
            let pt = if st.paramTypes.len > 0: st.paramTypes[0] else: ""
            if pt.len > 0 and st.returnType.len > 0 and pt != st.returnType:
              add(head & "a function applied n times is given its own result, so it gives what " &
                  "it takes; " & g & " takes " & pt & " and gives " & st.returnType & ".")
        var q = n.times
        while q != nil and q.kind == nParens: q = q.kids[0]
        if q != nil and ((q.kind == nNum and (q.num != ffloor(q.num) or q.num < 0)) or
                         (q.kind == nNeg and q.kids[0] != nil and q.kids[0].kind == nNum and
                          q.kids[0].num > 0)):
          add(head & writtenOf(n.times) & " is not a number of times: " & appliedTimes)
      if n.power != nil and n.fname notin windowFunctions and
         (n.fname in builtinNames or n.fname in funcNames):
        let bad = powerOnNameProblem(n)
        if bad.len > 0: add(writtenOf(n) & ", in " & where & ": " & bad)
      if n.fname == "\\mathcal{G}" and n.fname notin funcNames and
         (n.base.isNil or n.base.kind != nStr or n.base.str notin ["scale", "rate"]):
        add(writtenOf(n) & ", in " & where & ": " & gammaHow)
      for k in n.kids: walk(k, "", where)
      walk(n.power, "", where)
      walk(n.base, "", where)
      walk(n.times, "", where)
    of nRel:
      for k in n.kids: walk(k, after, where)
    of nIndex:
      accessChecks(n, where)
      for k in n.kids: walk(k, "", where)
    of nAccess:
      accessChecks(n, where)
      walk(n.kids[0], "", where)
      for st in n.steps:
        walk(st.pos, "", where)
        walk(st.cons, "", where)
    of nBrace:
      for k in n.kids: walk(k, "", where)
      for g in n.given: walk(g, "", where)
    of nUnsupported:
      if n.refusal.len > 0: add(n.refusal.strip(leading = false, chars = {'.'}) & " (in " & where & ").")
      elif n.what.len > 0: add(n.what & " cannot be used here (in " & where & ").")
    of nIntegral:
      if n.intMethod.len > 0:
        proc numeral(x: Node): bool =
          if x.isNil: return false
          case x.kind
          of nNum: true
          of nNeg, nParens: x.kids.len == 1 and numeral(x.kids[0])
          of nFrac: x.kids.len == 2 and numeral(x.kids[0]) and numeral(x.kids[1])
          of nBin: x.bop in {boAdd, boSub, boMul, boDiv, boPow} and x.kids.len == 2 and
                   numeral(x.kids[0]) and numeral(x.kids[1])
          else: false
        let o = n.intOpts
        if o != nil and not (o.kind == nTuple and o.kids.len == 2 and numeral(o.kids[0]) and numeral(o.kids[1])):
          add(writtenOf(n) & ", in " & where & ": a method's options are (rtol, atol), two numbers written " &
              "as numbers, as a system's tolerances are: \\texttt{" & n.intMethod & "}^{(10^{-12}, 10^{-14})}.")
        if n.intForm == ifRegion:
          add(writtenOf(n) & ", in " & where & ": a named method integrates between bounds, and a region " &
              "is not read by one; write the region's bounds as integrals inside each other " &
              "(\\int_{0}^{1} \\int_{0}^{1 - x} BODY \\mathrm{d}y \\mathrm{d}x), or leave the method out.")
      if n.kids.len >= 2 and (n.kids[0].isNil or n.kids[1].isNil):
        let which = if n.kids[0].isNil and n.kids[1].isNil: "no bounds"
                    elif n.kids[0].isNil: "no lower bound" else: "no upper bound"
        add(writtenOf(n) & ", in " & where & ": an integral is written with both its bounds, " &
            "\\int_{a}^{b} BODY \\mathrm{d}x, and this one has " & which & ". An integral here " &
            "is a number; one without bounds, an antiderivative, is fixed only up to a constant.")
      for k in n.kids: walk(k, "", where)
    of nGraphSet:
      for k in n.kids:
        if k != nil and k.kind == nUnsupported: continue
        var u = k
        while u != nil and u.kind in {nParens, nWhen}: u = u.kids[^1]
        if u.isNil or u.kind != nEdge:
          add(writtenOf(n) & ", in " & where & ": " & graphSetReason(writtenOf(k)))
          break
      for k in n.kids: walk(k, "", where)
    else:
      for k in n.kids: walk(k, "", where)
  type MergeCtx = enum mcValue, mcPattern, mcRelation
  proc mergeIn(j: JsonNode; ctx: MergeCtx; where: string) =
    if j.isNil: return
    if j.kind == JArray:
      for x in j: mergeIn(x, ctx, where)
      return
    if j.kind != JObject: return
    let t = jt(j)
    if t == "Parens":
      mergeIn(j{"expr"}, ctx, where)
      return
    if t == "LogicOp" and jop(j) == "\\merge" and ctx == mcValue:
      add(writtenOf(conv(j)) & ", in " & where & ": " & mergeReason)
      return
    if t == "LogicOp" and jop(j) in ["\\land", "\\lor", "\\oplus", "\\merge"] and ctx != mcValue:
      mergeIn(j{"left"}, ctx, where)
      mergeIn(j{"right"}, ctx, where)
      return
    if t == "Not" and ctx != mcValue:
      mergeIn(j{"expr"}, ctx, where)
      return
    if t == "RelOp" and jop(j) in ["\\in", "\\notin"]:
      mergeIn(j{"left"}, mcValue, where)
      mergeIn(j{"right"}, mcPattern, where)
      return
    if ctx == mcPattern:
      let b = bigOpOf(j)
      if b.ok:
        mergeIn(b.big, mcValue, where)
        mergeIn(b.body, mcPattern, where)
        return
    for k, v in j:
      if v.kind in {JObject, JArray}: mergeIn(v, mcValue, where)
  proc nameOf(j: JsonNode): string =
    if j.isNil or j.kind != JObject: return ""
    case jt(j)
    of "Symbol": j{"name"}.getStr
    of "StyledVar":
      if j{"style"}.getStr in ["small", "underparen", "underbrack", "overbrack", "underbrace"]: ""
      else: "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
    else: ""
  proc mentions(j: JsonNode; nm: string): bool =
    if j.isNil: return false
    case j.kind
    of JObject:
      if nameOf(j) == nm: return true
      for k, v in j:
        if mentions(v, nm): return true
    of JArray:
      for v in j:
        if mentions(v, nm): return true
    else: discard
    false
  proc selfDescribed(j: JsonNode; where: string) =
    if j.isNil or j.kind != JObject: return
    let t = jt(j)
    if t == "Parens":
      selfDescribed(j{"expr"}, where)
      return
    if t notin ["RelOp", "LogicOp", "DirectedEdge"] or jop(j) == "\\prec": return
    let l = if j.hasKey("left"): j{"left"} else: j{"from"}
    let r = if j.hasKey("right"): j{"right"} else: j{"to"}
    let nm = nameOf(l)
    if nm.len > 0:
      if mentions(r, nm):
        add(writtenOf(conv(j)) & ", in " & where & ": what " & nm & " is would depend on " & nm &
            " itself, a circle. A description says what its token is without the " &
            "token.")
    elif t == "LogicOp":
      selfDescribed(l, where)
      selfDescribed(r, where)
  var definedNames = initHashSet[string]()
  var tokenNames = initHashSet[string]()
  var functionNames = initHashSet[string]()
  var valueTypes = initTable[string, string]()
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      case st.kind
      of sVar:
        definedNames.incl st.name
        valueTypes[st.name] = st.varType
      of sFunc:
        definedNames.incl st.fnName
        functionNames.incl st.fnName
      of sSystem: definedNames.incl st.sysName
      of sTokens:
        for t in st.tokenNames: tokenNames.incl t
      else: discard
  for sts in [prog.stmts, prog.unused]:
    for st in sts:
      if st.kind == sDescribe:
        for t in ownTokens(st.describe):
          if t notin definedNames: tokenNames.incl t
  proc namesIn(j: JsonNode; into: var seq[string]) =
    if j.isNil: return
    case j.kind
    of JObject:
      let nm = nameOf(j)
      if nm.len > 0: into.add nm
      for k, v in j: namesIn(v, into)
    of JArray:
      for v in j: namesIn(v, into)
    else: discard
  proc tokensOf(table: JsonNode): seq[string] =
    var names: seq[string]
    namesIn(table{"trait"}, names)
    for nm in names:
      if nm in tokenNames and nm notin result: result.add nm
  proc boundRow(row: JsonNode; where: string) =
    var sides: seq[Node]
    var bounds = true
    proc parts(n: Node) =
      if n.kind == nRel and not n.bracketed and n.rop in {roLt, roLe, roGt, roGe}:
        parts(n.kids[0])
        parts(n.kids[1])
      else: sides.add unparen(n)
    let n = conv(row)
    parts(n)
    for i in 0 ..< sides.high:
      let (a, b) = (nodeName(sides[i]), nodeName(sides[i + 1]))
      if a notin tokenNames and b notin tokenNames: bounds = false
      for (nm, other) in [(a, sides[i + 1]), (b, sides[i])]:
        if nm in tokenNames and usesNames(other, toHashSet([nm])):
          add(writtenOf(n) & ", in " & where & ": it bounds " & nm & " by " & nm & " itself.")
    if sides.len < 2 or not bounds:
      add(writtenOf(n) & ", in " & where & ": a row of a describe.region: table is a bound of a token, with the " &
          "token alone on one side of <, >, \\leq or \\geq, as 0 < x < 1 or y \\leq 1 - x. What else is said of a token " &
          "goes under describe:, and an integral does not follow it.")
  proc aboutNothing(j: JsonNode; subjects: seq[string]): bool =
    var names: seq[string]
    namesIn(j, names)
    for nm in names:
      if nm in tokenNames or nm in subjects or nm notin definedNames: return false
    true
  proc unshown(n: Node): bool =
    n != nil and (n.kind == nUnsupported and n.sides.len == 0 or n.kids.anyIt(unshown(it)))
  proc shown(j: JsonNode): string =
    let u = unwrapParensJ(j)
    proc side(x: JsonNode): string =
      if jt(unwrapParensJ(x)) in ["RelOp", "LogicOp", "DirectedEdge"]: "(" & shown(x) & ")" else: shown(x)
    case jt(u)
    of "SquareBracket":
      let c = unwrapParensJ(u{"content"})
      let w = shown(c)
      return "[" & (if jt(c) == "Tuple": w[1 .. ^2] else: w) & "]"
    of "Operatorname": return "\\operatorname{" & u{"name"}.getStr & "}"
    of "Finv": return "\\Finv(" & shown(u{"expr"}) & ")"
    of "FuncCall":
      if elemsOfJ(u{"args"}).len == 0: return u{"name"}.getStr
    else: discard
    let n = conv(u)
    if n != nil: n.inParens = false
    if not unshown(n): return writtenOf(n)
    case jt(u)
    of "RelOp", "LogicOp": side(u{"left"}) & " " & jop(u) & " " & side(u{"right"})
    of "DirectedEdge": side(u{"from"}) & " " & jop(u) & " " & side(u{"to"})
    of "Not": "\\lnot " & side(u{"expr"})
    of "Tuple": "(" & elemsOfJ(u{"elements"}).mapIt(shown(it)).join(", ") & ")"
    else: writtenOf(n)
  var rowWhere = ""
  proc bareStatements(n: Node; ok: bool; where: string)
  proc bareText(n: Node): string =
    let was = n.inParens
    n.inParens = false
    result = writtenOf(n)
    n.inParens = was
  proc bracketProblem(j: JsonNode): string =
    let n = conv(j)
    if n != nil and n.kind == nUnsupported and n.refusal.len > 0:
      result = n.refusal
      result.removeSuffix('.')
    else: bareStatements(n, false, rowWhere)
  proc bareFunction(j: JsonNode): string =
    case jt(j)
    of "Operatorname": "\\operatorname{" & j{"name"}.getStr & "}"
    of "FuncCall": (if elemsOfJ(j{"args"}).len == 0: j{"name"}.getStr else: "")
    else: (if nameOf(j) in functionNames and nameOf(j) notin tokenNames: nameOf(j) else: "")
  proc mergeMark(j: JsonNode): string =
    let u = unwrapParensJ(j)
    case jt(u)
    of "LogicOp":
      result = mergeMark(u{"left"})
      if result.len == 0: result = mergeMark(u{"right"})
    of "Not": result = mergeMark(u{"expr"})
    of "RelOp":
      if jop(u) in ["\\in", "\\notin"]: result = mergeMark(u{"right"})
    else:
      let v = if jt(u) == "StringLiteral" and not u{"text"}.getBool: u{"value"}.getStr else: ""
      if isMark(u) or v in positionTypes:
        return "\\merge joins two pieces of a text, and " & shown(u) & " is not one: " &
          (if isMark(u): "it says that a token's instances may differ" else: "it is a position, with no text of its own")
  proc kindProblem(j: JsonNode; subjects: seq[string]): string =
    let u = unwrapParensJ(j)
    let f = bareFunction(u)
    if f.len > 0 and f notin subjects:
      return f & " is a function, and nothing is in a function: what it gives is " & f & "(..)"
    case jt(u)
    of "SquareBracket": bracketProblem(u)
    of "LogicOp":
      let m = if jop(u) == "\\merge": mergeMark(u) else: ""
      let l = if m.len > 0: m else: kindProblem(u{"left"}, subjects)
      if l.len > 0: l else: kindProblem(u{"right"}, subjects)
    of "Not": kindProblem(u{"expr"}, subjects)
    of "Tuple", "Set":
      for e in elemsOfJ(u{"elements"}):
        if jt(unwrapParensJ(e)) == "RelOp":
          return shown(e) & " is a statement, and no element of a list: a description says one thing, and the next is one of its own"
      ""
    of "RelOp":
      if aboutTokens(u):
        let links = chainOf(u, chainOps)
        for i, t in links.terms:
          if jt(unwrapParensJ(t)) == "RelOp":
            return "its part " & shown(t) & " is a statement, true or false, and no count is compared with one"
          if i > 0 and not aboutTokens(%*{"_type": "RelOp", "left": links.terms[i - 1], "right": t}):
            return "its part " & shown(links.terms[i - 1]) & " " & links.ops[i - 1] & " " & shown(t) & " has no count in it, and " &
              "says nothing of what a token may be"
        ""
      else: shown(u) & " is a statement, true or false, and is written in square brackets, [" & shown(u) & "]"
    else: ""
  proc mergeProblem(l, r: JsonNode): string =
    var names: seq[string]
    var other = false
    proc leaves(j: JsonNode) =
      let u = unwrapParensJ(j)
      case jt(u)
      of "SquareBracket": leaves(u{"content"})
      of "LogicOp":
        leaves(u{"left"})
        leaves(u{"right"})
      of "RelOp":
        if jop(u) notin ["\\in", "\\notin"]: other = true
        elif nameOf(unwrapParensJ(u{"left"})) notin names: names.add nameOf(unwrapParensJ(u{"left"}))
      else: discard
    leaves(l)
    leaves(r)
    if other: return "\\merge joins two things one token is in, (NAME \\in X) \\merge (NAME \\in Y), and one side " &
        "here says something else"
    let m = mergeMark(l) & mergeMark(r)
    if m.len > 0: return m
    if names.len > 1: return "\\merge joins two things one token is in, and this row has " & names.join(" and ")
  proc rowProblem(row: JsonNode; subjects: seq[string]; whole = true; typed = false): string =
    let u = unwrapParensJ(row)
    proc says(what: string): string =
      (if whole: "the row is " else: "its part " & shown(u) & " is ") & what & ", which says nothing"
    proc both(a, b: JsonNode): string =
      result = rowProblem(a, subjects, false, typed)
      if result.len == 0: result = rowProblem(b, subjects, false, typed)
    proc bracketed(what: string): string =
      (if whole: "" else: "its part " & shown(u) & ": ") & what & "; as a statement, true or false, it is " &
        (if whole: "a table's row" else: "written") & " in square brackets, [" & shown(u) & "]"
    case jt(u)
    of "SquareBracket": return bracketProblem(u)
    of "TypedAs": return rowProblem(u{"expr"}, subjects, whole, true)
    of "BoldParens": return ""
    of "Not": return rowProblem(u{"expr"}, subjects, false, typed)
    of "Symbol", "StyledVar", "Bullet", "Operatorname": return says("a name alone")
    of "Tuple": return "the row is a list, which says nothing: a row is one statement, and the next goes after \\\\"
    of "LogicOp":
      if jop(u) != "\\forall":
        let m = if jop(u) == "\\merge": mergeProblem(u{"left"}, u{"right"}) else: ""
        return if m.len > 0: m else: both(u{"left"}, u{"right"})
      if jop(unwrapParensJ(u{"left"})) in ["\\Rsh", "\\Mapsto"]: return ""
      return says("a value")
    of "BinOp":
      let l = unwrapParensJ(u{"left"})
      if jt(l) == "BinOp" and nameOf(unwrapParensJ(l{"right"})) == "\\merge":
        let m = mergeProblem(l{"left"}, u{"right"})
        return if m.len > 0: m else: both(l{"left"}, u{"right"})
      let big = bigOpOf(u)
      if big.ok and big.op in ["\\bigvee", "\\bigwedge", "\\bigoplus"]: return bracketed("it is worked out to one truth value")
      return says("a value")
    of "FuncCall":
      if u{"name"}.getStr in functionNames: return bracketed("it is what a function gives")
      return says("a value")
    of "DirectedEdge":
      if jop(u) != "\\mapsto": return says("a path with no graph")
      let cond = conv(u{"from"})
      if cond.kind == nUnsupported and cond.refusal.len > 0: return cond.refusal.strip(leading = false, chars = {'.'})
      if jt(u{"from"}) == "SquareBracket" or jt(u{"from"}) == "Boolean" and u{"from"}{"in_parens"}.getBool:
        return rowProblem(u{"to"}, subjects, false, typed)
      return "a row [S] \\mapsto (ROW) has its condition S in square brackets, as it is true or false: " &
        "[x > 2] \\mapsto (NAME \\in \\textsf{Int})"
    of "RelOp": discard
    else: return says("a value")
    let op = jop(u)
    let l = unwrapParensJ(u{"left"})
    case op
    of "\\triangleright": return bracketed("\\triangleright is a test of a function, and says nothing of a token")
    of "\\ni": return bracketed("\\ni compares two values, and describes no token")
    of "\\sim":
      let r = unwrapParensJ(u{"right"})
      if jt(r) == "FuncCall" and r{"name"}.getStr.startsWith("\\mathcal{") and r{"name"}.getStr in builtinNames: return ""
      return "\\sim gives a token its distribution, written out, as NAME \\sim \\mathcal{N}(100, 25), and " &
        shown(r) & " is not that"
    of "\\in", "\\notin":
      if jop(l) in ["\\leadsto", "\\looparrowleft"]: return says("a path, a graph")
      if aboutNothing(l, subjects): return bracketed("it says what " & shown(l) & " is in, and that is not a token")
      return kindProblem(u{"right"}, subjects)
    of "<", ">", "\\leq", "\\geq", "\\le", "\\ge", "=", "\\neq": discard
    else: return ""
    let links = chainOf(u, chainOps)
    let terms = links.terms.mapIt(unwrapParensJ(it))
    if links.ops.anyIt(it in claimOps): return bracketed("it compares two values, and describes no token")
    for t in terms:
      if jt(t) == "RelOp":
        return "its part " & shown(t) & " is a statement, true or false, and as a value it is written in square brackets, [" & shown(t) & "]"
    if not typed and terms.anyIt(jt(it) == "Cardinality") and not terms.anyIt(nameOf(it).len > 0):
      return "a count compared on its own says nothing"
    if aboutNothing(u, subjects): return bracketed("it compares values, and names no token")
    for t in terms:
      let nm = nameOf(t)
      let k = if jt(t) == "GraphSet": "graph"
              elif nm in tokenNames or nm in subjects: ""
              else: valueTypes.getOrDefault(nm)
      if k in ["graph", "dist"]:
        return bracketed(shown(t) & " is a " & (if k == "graph": k else: "distribution") &
                         ", and no text or number is compared with one")
    ""
  proc typedRows(j: JsonNode; where: string; header: seq[string]; hasHeader: bool) =
    if j.isNil: return
    case j.kind
    of JObject:
      if jt(j) == "TypedAs":
        let text = writtenOf(conv(j))
        if not hasHeader:
          add(text & ", in " & where & ": \\left. .. \\right|_{NAME \\colon \\textsf{ROLE}} reads a " &
              "name of a description's header, in a table with a header (NAME \\\\ \\hline, " &
              "then its rows).")
        for b in j{"bindings"}.elems:
          let bn = nameOf(b{"name"})
          let ty = b{"type"}.getStr
          if hasHeader and bn notin header:
            add(text & ", in " & where & ": " & (if bn.len > 0: bn else: writtenOf(conv(b{"name"}))) &
                " is not a name of the description's header (" & header.join(", ") & "), so " &
                "check gives it no value to read as " & typeText(ty) & ".")
          if ty notin ["Int", "Float", "Bool", "String", "List", "Graph", "Distribution", tokenRole]:
            add(text & ", in " & where & ": a name is read with the role Int, Float, Bool, " &
                "String, List, Graph or Distribution, or is a token, \\textcircled{t}, not " & typeText(ty) & ".")
      for k, v in j: typedRows(v, where, header, hasHeader)
    of JArray:
      for v in j: typedRows(v, where, header, hasHeader)
    else: discard
  proc retired(j: JsonNode; where: string) =
    if j.isNil: return
    case j.kind
    of JObject:
      let t = jt(j)
      if t == "RelOp" and jop(j) == "\\neq":
        let r = unwrapParensJ(j{"right"})
        let nm = if jt(r) == "Symbol": r{"name"}.getStr else: ""
        if nm in ["\\varnothing", "\\emptyset"]:
          add(writtenOf(conv(j)) & ", in " & where & ": not empty is written \\notin " &
              "\\varnothing (and empty \\in \\varnothing).")
      if t in ["BinOp", "Subscript"]:
        var b = j
        while jt(b) in ["BinOp", "Subscript"]:
          b = unwrapParensJ(if jt(b) == "BinOp": b{"left"} else: b{"base"})
        if jt(b) == "StringLiteral" and not b{"text"}.getBool and
           (t == "Subscript" or jop(j) == "^") and not unsharedForm(j).ok:
          proc shown(x: JsonNode): string =
            let u = unwrapParensJ(x)
            case jt(u)
            of "StringLiteral":
              (if u{"text"}.getBool: "\\text{" else: "\\textsf{") & u{"value"}.getStr & "}"
            of "BinOp": shown(u{"left"}) & "^{" & shown(u{"right"}) & "}"
            of "Subscript": shown(u{"base"}) & "_{" & shown(u{"subscript"}) & "}"
            of "Symbol": u{"name"}.getStr
            else: writtenOf(conv(u))
          add(shown(j) & ", in " & where & ": a type takes no superscript or " &
              "subscript, but \\textsf{Unshared}'s: \\textsf{Unshared}^{\\texttt{Distinct}}, " &
              "\\textsf{Unshared}_{\\texttt{Consumes}}, or both.")
          return
      for k, v in j: retired(v, where)
    of JArray:
      for v in j: retired(v, where)
    else: discard
  proc declared(j: JsonNode; where: string; header: seq[string] = @[]) =
    let u = unwrapParensJ(j)
    case jt(u)
    of "LogicOp":
      declared(u{"left"}, where, header)
      declared(u{"right"}, where, header)
    of "RelOp":
      let op = jop(u)
      if op in ["\\subset", "\\subseteq", "\\supset", "\\supseteq"]:
        let w = writtenOf(conv(u))
        add(w & ", in " & where & ": " & op & " relates two lists, and is not a description of a " &
            "token; as a statement, true or false, it is a table's row in square brackets, [" & w & "], and " &
            "in a condition inside a description it is the lists' relation.")
        return
      let l = nameOf(u{"left"})
      if l.len == 0 or l in values or l in header: return
      if op in ["\\in", "\\notin"]:
        let r = unwrapParensJ(u{"right"})
        if jt(r) == "Symbol" and r{"name"}.getStr == "\\emptyset":
          add(writtenOf(conv(u)) & ", in " & where & ": \\emptyset is the empty list, and no " &
              "description of a token; empty text is \\in \\varnothing (not empty \\notin " &
              "\\varnothing), and a token that is a list is \\in \\textsf{List}.")
    else: discard
  proc plainMarks(j: JsonNode): JsonNode =
    if j.isNil: return j
    case j.kind
    of JObject:
      if unsharedForm(j).ok: return %*{"_type": "StringLiteral", "value": "Unshared"}
      result = newJObject()
      for k, v in j: result[k] = plainMarks(v)
    of JArray:
      result = newJArray()
      for v in j: result.add plainMarks(v)
    else: result = j
  proc placed(j: JsonNode; where: string) =
    let e = placementError(conv(j), pcPlain)
    if e.len > 0: add(where & ": " & e)
  type GraphPlace = enum gpValue, gpListed, gpEdge, gpNode
  proc graphParts(n: Node; where: string; at = gpValue): bool =
    if n.isNil or at == gpEdge and n.kind notin {nParens, nWhen, nEdge}: return false
    var found = false
    proc part(k: Node; place = gpValue) =
      if graphParts(k, where, place): found = true
    proc misplaced(x: Node; why: string) =
      add(writtenOf(x) & ", in " & where & ": " & why)
      found = true
    proc inside(x: Node): Node =
      result = x
      while result != nil and result.kind == nParens: result = result.kids[0]
    case n.kind
    of nParens: part(n.kids[0], at)
    of nGraphSet:
      for k in n.kids: part(k, gpEdge)
    of nWhen:
      part(n.kids[0])
      part(n.kids[1], at)
    of nEdge:
      if at == gpEdge and n.relOp != "\\leadsto":
        part(n.kids[0], gpNode)
        part(n.kids[1], gpNode)
        part(n.kids[2])
      elif n.relOp == "\\leadsto":
        misplaced(n, "a path is found in a graph, and is written with it: (A \\leadsto B) \\in GRAPH, which is the path " &
                  "itself, a graph.")
      else:
        misplaced(n, "an edge joins two nodes in a graph, \\bold{\\lbrace} A \\to B \\bold{\\rbrace}" &
                  (if at == gpListed: " (\\lbrace .. \\rbrace makes a list)" else: "") &
                  ", and one kind of edge is written \\boxed{\\to}.")
    of nNodeId:
      if at == gpNode:
        for k in n.kids: part(k)
      else:
        misplaced(n, "a node selector, \\overparen{NODE \\colon ID}, is written only inside its graph, or at an end of a " &
                  "path, (\\overparen{..} \\leadsto B) \\in GRAPH.")
    of nPath:
      part(n.kids[0], gpNode)
      part(n.kids[1], gpNode)
      part(n.kids[2])
    of nIntegral:
      let path = n.intForm == ifLine and n.kids.len == 4
      for i, k in n.kids: part(k, if path and i < 2: gpNode else: gpValue)
    of nBrace:
      for k in n.slots: part(k, gpListed)
      for k in n.given: part(k)
    of nCall:
      for i, k in n.kids:
        part(k, if i == 1 and n.fname == "\\operatorname{neighbors}": gpNode else: gpValue)
      part(n.power)
      part(n.base)
      part(n.times)
    of nRel:
      let asked = if n.rop in {roIn, roNotIn}: 0 elif n.rop == roNi: 1 else: -1
      for i, k in n.kids:
        let e = inside(k)
        if i == asked and e != nil and e.kind == nEdge and e.relOp != "\\leadsto":
          misplaced(n, "what is asked of a graph is a path, (A \\leadsto B) \\in G, or a round trip, " &
                    "(A \\looparrowleft B) \\in G; two nodes with an edge between them, (A \\to B) \\in G, are not.")
        else: part(k)
    else:
      for k in kidsOf(n): part(k)
    found
  proc describeMerges(d: JsonNode) =
    let name = d{"name"}.getStr
    let tr = d{"trait"}
    if tr != nil and tr.kind == JObject and jt(tr) == "Constraints":
      var ruleOps: seq[string]
      ruleOpsIn(tr, ruleOps)
      let rules = d{"evaluator"}.getBool or ruleOps.len > 0
      var header: seq[string]
      if d{"params"} != nil and d{"params"}.kind == JArray:
        for p in d{"params"}: header.add p.getStr
      var subjects = header
      for row in tr{"statements"}.elems:
        if jt(row) == "RelOp" and jop(row) in ["\\Rsh", "\\Mapsto"]: namesIn(row{"left"}, subjects)
      var k = 0
      for row in tr{"statements"}.elems:
        inc k
        let where = "the description " & name & ", row " & $k
        rowWhere = where
        if graphParts(conv(row), where): continue
        if d{"evaluator"}.getBool or not rules:
          let rp = if row{"order_row"}.getBool: ""
                 elif not rules and jop(unwrapParensJ(row)) == "\\prec": "\\prec is written only in an evaluator's order of operations"
                 else: rowProblem(row, subjects)
          if rp.len > 0:
            add(shown(row) & ", in " & where & ": " & rp & ". A row says what a token is, as NAME \\in \\textsf{Alpha} or NAME > 3, " &
                (if rules: "or gives an action its template or its value." else: "or is a statement in square " &
                    "brackets, [S]."))
            continue
        retired(row, where)
        typedRows(row, where, header, header.len > 0)
        declared(row, where, header)
        mergeIn(row, mcRelation, where)
        if d{"region"}.getBool: boundRow(row, where) else: selfDescribed(row, where)
        positionsIn(conv(plainMarks(row)), where)
        someUse(conv(row), where)
        if not rules: placed(plainMarks(row), where)
    else:
      let where = "the description of " & name
      rowWhere = where
      if graphParts(conv(tr), where): return
      let rp = rowProblem(tr, if name in valueTypes: @[name] else: @[])
      if rp.len > 0:
        add(shown(tr) & ", in " & where & ": " & rp & ". A description says what a token is, " &
            "as NAME \\in \\textsf{Alpha} or NAME > 3.")
        return
      retired(tr, where)
      typedRows(tr, where, @[], false)
      declared(tr, where)
      mergeIn(tr, mcRelation, where)
      selfDescribed(tr, where)
      positionsIn(conv(plainMarks(tr)), where)
      someUse(conv(tr), where)
      placed(plainMarks(tr), where)
  var outputNo = 0
  var systemNames: seq[string]
  for st in prog.stmts & prog.unused:
    if st.kind == sSystem: systemNames.add st.sysName
  proc bareIn(n: Node): bool =
    if n.isNil or n.bracketed or n.inBrackets: return false
    case n.kind
    of nRel:
      if n.rop == roSim: return false
      for k in n.kids:
        var x = k
        while x != nil and x.kind == nParens: x = x.kids[0]
        if x != nil and x.kind == nAccess: return false
      true
    of nCall: n.fname.startsWith(usedWithMark)
    of nLogic, nNot, nParens:
      for k in n.kids:
        if bareIn(k): return true
      false
    of nBigLogic: n.kids.len > 0 and bareIn(n.kids[^1])
    else: false
  proc noStatement(n: Node; of1, where: string): bool =
    let u = unparen(n)
    if u.isNil or not (u.kind in valueKinds or u.kind == nStr): return false
    if u.kind in {nSum, nProd} and u == n and not u.inParens: return false
    add(of1 & ", in " & where & ": " & writtenOf(u) & " is a value, neither true nor false: " &
        "\\lor, \\land, \\oplus, \\lnot and a condition take statements, as [x > 2] \\lor [x = 1].")
    true
  proc condition(n: Node; where: string) =
    let u = unparen(n)
    if u != nil and u.kind == nTuple:
      for k in u.kids: condition(k, where)
    elif not noStatement(n, "the condition " & writtenOf(n), where): bareStatements(n, true, where)
  proc choices(n: Node; where: string) =
    let u = unparen(n)
    if u != nil and u.kind in {nLogic, nNot} and not u.bracketed:
      for k in u.kids: choices(k, where)
    else: bareStatements(u, false, where)
  proc bareStatements(n: Node; ok: bool; where: string) =
    if n.isNil: return
    let here = ok or n.bracketed or n.inBrackets
    if n.kind in {nLogic, nNot, nBigLogic}:
      for k in (if n.kind == nBigLogic: @[n.kids[^1]] else: n.kids):
        if noStatement(k, bareText(n), where): return
    case n.kind
    of nLogic, nNot, nBigLogic:
      if not here and bareIn(n):
        add(writtenOf(n) & ", in " & where & ": " & statementAsValue(writtenOf(n)))
        return
      for k in n.kids: bareStatements(k, here, where)
    of nRel:
      var accessSide = false
      for k in n.kids:
        var x = k
        while x != nil and x.kind == nParens: x = x.kids[0]
        if x != nil and x.kind == nAccess: accessSide = true
      if not here and not accessSide and n.rop != roSim:
        var listSide = false
        if n.kind == nRel:
          for k in n.kids:
            var x = k
            while x != nil and x.kind == nParens: x = x.kids[0]
            if x != nil and x.kind in {nTuple, nAccess, nBrace}: listSide = true
        add(writtenOf(n) & ", in " & where & ": " & statementAsValue(writtenOf(n)) &
            (if listSide: " To compare each element of a list, write it in a brace, " &
                          "\\lbrace LIST_{\\small{idx}} > x \\rbrace." else: ""))
        return
      for i, k in n.kids:
        let u = unparen(k)
        if i == 1 and n.rop in {roIn, roNotIn} and u != nil and u.kind in {nLogic, nNot} and not u.bracketed:
          if n.descJ.isNil: choices(u, where)
        elif u != nil and u.kind == nRel and not u.bracketed and (i == 0 or n.descJ.isNil) and not (i == 1 and chained(n)):
          add(bareText(n) & ", in " & where & ": " & bareText(u) & " is a statement, true or false, and as a value in " &
              "another one it is written in square brackets, [" & bareText(u) & "]" &
              (if n.ropText in chainOps and u.ropText in chainOps: "; without parentheses, A < B = C is one chain, A < B and B = C."
               else: "."))
        elif i == 0 or n.descJ.isNil: bareStatements(k, i == 1 and chained(n) and here, where)
    of nParens, nTuple:
      for k in n.kids: bareStatements(k, here, where)
    of nWhen:
      bareStatements(n.kids[0], true, where)
      bareStatements(n.kids[1], ok, where)
    of nCases:
      for i, k in n.kids:
        if i mod 2 == 1: condition(k, where) else: bareStatements(k, false, where)
    of nBrace:
      for k in n.slots: bareStatements(k, true, where)
      for k in n.given: condition(k, where)
    of nBold:
      for k in n.kids: bareStatements(k, true, where)
    of nTypedAs:
      for k in n.kids: bareStatements(k, here, where)
    of nAccess:
      bareStatements(n.kids[0], false, where)
      for st in n.steps:
        bareStatements(st.pos, false, where)
        condition(st.cons, where)
    of nCall:
      if n.fname == "\\Pr":
        for k in n.kids:
          if k != nil and k.kind == nBrace:
            for sl in k.slots: bareStatements(sl, true, where)
            for g in k.given: bareStatements(g, true, where)
          else:
            bareStatements(k, true, where)
      elif n.fname.startsWith(usedWithMark) and not here:
        add(writtenOf(n) & ", in " & where & ": " & statementAsValue(writtenOf(n)))
        return
      elif n.fname == "\\mathds{I}":
        for k in n.kids:
          if not noStatement(k, writtenOf(n), where): bareStatements(k, true, where)
      elif n.fname in systemNames:
        discard
      else:
        for k in n.kids: bareStatements(k, false, where)
      bareStatements(n.power, false, where)
      bareStatements(n.base, false, where)
      bareStatements(n.times, false, where)
    else:
      for k in n.kids: bareStatements(k, false, where)

  proc ownName(name, where, what: string) =
    let o = reservedFor(name)
    if o.len > 0:
      add(name & ", in " & where & ": " & name & " is reserved for " & o &
          ", so it is not " & what & ": write another name.")
  proc regionProblem(n: Node; region: string; tokens: seq[string]; where: string): bool =
    let start = region & ", in " & where & ": "
    if region notin tableOf:
      add(start & "the region of an integral is a table of describe.region:, NAME \\colonequals " &
          "\\begin{tabular}{|l} x, y \\\\ \\hline 0 < x < 1 \\\\ 0 < y < x \\end{tabular}, and " & region &
          " is not one.")
      return true
    if not tableOf[region]{"region"}.getBool:
      let what = if tableOf[region]{"evaluator"}.getBool: "an evaluator" else: "a table of describe:"
      add(start & "this is " & what & ", and the region of an integral is a table of describe.region:, whose rows are " &
          "all bounds of tokens, as 0 < x < 1 or 0 < y < x.")
      return true
    if sorted(n.intVars) != sorted(tokens) or sorted(n.intDiffs) != sorted(tokens):
      let each = tokens.join(", ")
      add(writtenOf(n) & ", in " & where & ": the variables of an integral over " & region & " are the tokens in " &
          region & "'s rows, each written once before \\in and once with its \\mathrm{d}: here " & each & ".")
      return true
    false
  proc binders(n: Node; bound, params: seq[string]; where: string) =
    if n.isNil: return
    var vars: seq[string]
    var what = ""
    case n.kind
    of nSum, nProd, nBigLogic, nBigFold:
      vars = @[n.iterVar]
      what = bigOpName(n)
    of nLimit:
      if n.limVar.len > 0:
        vars = @[n.limVar]
        what = "\\lim"
    of nIntegral:
      what = "integral"
      if n.intVar.len > 0: vars.add n.intVar
      for v in n.intVars:
        if v notin vars: vars.add v
      for v in n.intDiffs:
        if v notin vars: vars.add v
    else: discard
    var regionTokens: seq[string]
    if n.kind == nIntegral and n.intForm == ifRegion:
      let region = nodeName(n.kids[0])
      if region in tableOf: regionTokens = tokensOf(tableOf[region])
      if regionProblem(n, (if region.len > 0: region else: writtenOf(n.kids[0])), regionTokens, where): return
    var inner = bound
    for v in vars:
      if reservedFor(v).len > 0:
        ownName(v, where, (if what == "integral": "an integral's variable (\\mathrm{d}" & v & ")"
                           else: "the variable of a " & what))
        inner.add v
        continue
      let other =
        if v in params: "a parameter of the function"
        elif v in bound: "already the variable of an operator around it"
        elif v in definedNames: "a name defined elsewhere in the program"
        elif v in tokenNames and v notin regionTokens:
          "a token, and only an integral over a region, \\iint_{(x, y) \\in R}, has tokens for its variables"
        else: ""
      if other.len > 0:
        let shown = if what == "integral": "the integral's variable " & v & " (\\mathrm{d}" & v & ")"
                    else: "the " & what & "'s variable " & v
        add(v & ", in " & where & ": " & shown & " is " & other &
            ". The variable of a \\lim, a \\sum, a \\prod, a big operator or an integral is a name of its own, used " &
            "nowhere else: write another name.")
      inner.add v
    for k in kidsOf(n): binders(k, inner, params, where)

  proc countsIn(j: JsonNode; where: string; termOK: bool) =
    if j.isNil: return
    case j.kind
    of JArray:
      for v in j: countsIn(v, where, false)
    of JObject:
      let t = j{"_type"}.getStr
      if t == "StringLiteral" and not j{"text"}.getBool and j{"value"}.getStr == "CharCount":
        if not termOK: add("\\textsf{CharCount}, in " & where & ": " & charCountUse)
        return
      if t == "CharLen": return
      if t == "RelOp" and jop(j) in ["<", ">", "\\leq", "\\geq", "\\le", "\\ge", "=", "\\neq"]:
        var terms: seq[JsonNode]
        proc gather(x: JsonNode) =
          if x != nil and x.kind == JObject and x{"_type"}.getStr == "RelOp" and
             jop(x) in ["<", ">", "\\leq", "\\geq", "\\le", "\\ge", "=", "\\neq"]:
            gather(x{"left"})
            gather(x{"right"})
          else: terms.add x
        gather(j)
        var counts = 0
        for x in terms:
          let u = unwrapParensJ(x)
          if u{"_type"}.getStr == "Cardinality" or
             (u{"_type"}.getStr == "StringLiteral" and not u{"text"}.getBool and
              u{"value"}.getStr == "CharCount"):
            inc counts
        if counts > 1:
          add(writtenOf(conv(j)) & ", in " & where & ": two counts are compared; a count, " &
              "\\textsf{CharCount} or \\#(..), is compared with numbers, as " &
              "X \\in (\\textsf{CharCount} < 4) or X \\in (2 < \\#(\\text{ab}) \\leq 4).")
        for x in terms: countsIn(unwrapParensJ(x), where, counts >= 1)
        return
      for _, v in j: countsIn(v, where, false)
    else: discard

  proc namesOnce() =
    var made = initOrderedTable[string, seq[string]]()
    for sts in [prog.stmts, prog.unused]:
      for st in sts:
        case st.kind
        of sVar: made.mgetOrPut(st.name, @[]).add (if st.isTemplate: "a template" else: "a definition")
        of sFunc: made.mgetOrPut(st.fnName, @[]).add "a function"
        of sSystem: made.mgetOrPut(st.sysName, @[]).add "a system"
        of sDescribe:
          if hasOwnName(st.describe):
            made.mgetOrPut(st.describe{"name"}.getStr, @[]).add describedAs(st.describe)
        else: discard
    for sts in [prog.stmts, prog.unused]:
      for st in sts:
        let toks = if st.kind == sTokens: st.tokenNames
                   elif st.kind == sDescribe: ownTokens(st.describe)
                   else: @[]
        for t in toks:
          if t in made and "a token" notin made[t]: made[t].add "a token"
    for name, kinds in made:
      if kinds.len > 1:
        add(name & ": the program defines it " & $kinds.len & " times (" & kinds.sorted.join(", ") &
            "). A name is defined once, as one thing; only a token may be described more than once, " &
            "NAME \\in WHAT, and all of it holds.")

  proc twice(names: seq[string]; where, what: string) =
    for i, p in names:
      if p in names[0 ..< i]:
        add(p & ", in " & where & ": it is written there twice, and " & what & " has a name of its own. Write " &
            "another name.")

  proc expression(n: Node; where: string; params: seq[string] = @[]) =
    let misplaced = graphParts(n, where)
    walk(n, "", where)
    if not misplaced: bareStatements(n, false, where)
    binders(n, @[], params, where)
  proc stmt(st: Stmt; unused: bool) =
    let never = if unused: ", which nothing uses" else: ""
    case st.kind
    of sVar:
      ownName(st.name, "its definition" & never, "a definition's name")
      someUse(st.body, st.name & never)
      expression(st.body, st.name & never)
    of sFunc:
      ownName(st.fnName, "its definition" & never, "a function's name")
      for p in st.params:
        ownName(p, "the function " & st.fnName, "a function's parameter")
      twice(st.params, "the function " & st.fnName, "each of its parameters")
      someUse(st.fnBody, "the function " & st.fnName & never)
      for p in st.params:
        if reservedFor(p).len > 0: continue
        let what =
          if p in definedNames: "a name defined elsewhere in the program"
          elif p in tokenNames: "a token"
          else: ""
        if what.len > 0:
          add(p & ", in the function " & st.fnName & ": its parameter " & p & " is " & what &
              ". A function's parameter is a name of its own, used nowhere else: write another name.")
      expression(st.fnBody, "the function " & st.fnName & never, st.params)
    of sOutput:
      for e in st.exprs:
        inc outputNo
        someUse(e, "output " & $outputNo)
        expression(e, "output " & $outputNo)
    of sDescribe:
      let dn = st.describe{"name"}.getStr
      if dn.len > 0: ownName(dn, "its description", "a description's name")
      for p in elemsOfJ(st.describe{"params"}):
        if p.kind == JString:
          ownName(p.getStr, "the description " & dn, "a variable of a description's table")
      let header = elemsOfJ(st.describe{"params"}).mapIt(it.getStr)
      if hasOwnName(st.describe) and (dn in header or mentions(st.describe{"trait"}, dn)):
        add(dn & ": its own name is written after its \\colonequals. A name is defined once, by what follows its " &
            "\\colonequals, and is no part of that: write another name there.")
      twice(header, "the description " & dn & "'s header", "each name there")
      describeMerges(st.describe)
      countsIn(st.describe{"trait"}, "the description " & dn, false)
    of sTokens:
      for t in st.tokenNames: ownName(t, "the token: line", "a token")
    of sSystem:
      ownName(st.sysName, "its definition", "a system's name")
      for h in elemsOfJ(st.sysJson{"header"}):
        if h{"token"} != nil and h{"token"}.kind == JString:
          ownName(h{"token"}.getStr, "the system " & st.sysName, "a system's token")
    else: discard
    for (j, where) in workedOut(st):
      let n = conv(j)
      inRow = st.kind == sDescribe
      inSystem = st.kind == sSystem
      if jt(j) != "SquareBracket" or n.kind != nUnsupported or n.refusal.len == 0: expression(n, where)
      inRow = false
      inSystem = false
  namesOnce()
  for st in prog.stmts: stmt(st, false)
  for st in prog.unused: stmt(st, true)
  errs
