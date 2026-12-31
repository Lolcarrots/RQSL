proc descValue(rt: Runtime; j: JsonNode; sc: Scope): Value =
  if jt(j) != "SomeOf": return rt.eval(conv(j), sc)
  try: rt.eval(conv(j), phScope(sc))
  except RtError as e:
    e.msg = shownSome(e.msg)
    raise

proc tctx(rt: Runtime; sc: Scope): TCtx =
  let s = sc
  var known: Table[pointer, tuple[j: JsonNode, v: Value]]
  TCtx(te: rt.traits,
       lookupVar: proc (name: string): Value = s.lookup(name),
       evalIn: proc (captured: string; j: JsonNode): bool =
         memberOf(roIn, captureToValue(captured), rt.eval(conv(j), s), held = true).toBool,
       evalJ: proc (j: JsonNode): Value =
         if jt(j) != "SomeOf" and not isAccess(j): return rt.descValue(j, s)
         let key = cast[pointer](j)
         if key notin known: known[key] = (j, rt.descValue(j, s))
         known[key].v,
       evalBound: proc (j: JsonNode; name: string; v: Value): Value =
         let local = newScope(s)
         local.define(name, v)
         for w in ["small", "underparen", "underbrack", "overbrack", "underbrace"]:
           local.define("\\" & w & "{" & name & "}", v)
         rt.descValue(unwrapParensJ(j), local),
       memberVal: proc (x, set: Value): bool = memberOf(roIn, x, set, held = true).toBool,
       evalBinds: proc (j: JsonNode; binds: seq[(string, Value)]): Value =
         let local = newScope(s)
         for b in binds: local.define(b[0], b[1])
         rt.eval(conv(j), local))

proc templateValue*(rt: Runtime; body: Node; sc: Scope): Value =
  var elems: seq[Value]
  if body != nil and body.kind == nTuple:
    for e in body.kids:
      if e.isNil: continue
      case e.kind
      of nStr: elems.add newStr(e.str)
      of nStyled: elems.add newToken("\\" & e.style & "{" & e.sname & "}")
      of nSym: elems.add newToken(e.sym)
      else: elems.add rt.eval(e, sc)
  result = newList(elems)
  result.isTemplate = true

proc givenValue(sc: Scope; nm: string): Value =
  var s = sc
  while s != nil and not s.isGlobal:
    if nm in s.vars: return s.vars[nm]
    s = s.parent

const lenUse* = "\\l_{..} is a token's character count, and takes a token, as \\l_{\\mathrm{s}}."

proc charLen*(rt: Runtime; n: Node; sc: Scope): Value =
  let k = n.kids[0]
  let nm = case k.kind
           of nStyled: "\\" & k.style & "{" & k.sname & "}"
           of nSym: k.sym
           else: ""
  if nm.len == 0 or nm notin rt.traits.tokenNames:
    fail(writtenOf(n) & ": " & lenUse)
  let c = tctx(rt, sc)
  let v = sc.lookup(lenKey(nm))
  if v != nil: return (if v.kind == vkStr: newInt(charCount(v.s)) else: v)
  let given = givenValue(sc, nm)
  var tok = nm
  if given != nil:
    if given.kind == vkToken: tok = given.tok
    elif given.kind in {vkStr, vkInt, vkFloat, vkBool}: return newInt(charCount(textOf(given)))
    else: fail("\\l_{" & nm & "}: " & kindText(given) & " has no character count.")
  let f = fixedCharCount(c, tok)
  if f >= 0: return newInt(f)
  newType("\\l_{" & tok & "}")

proc valueJson(v: Value): JsonNode =
  case v.kind
  of vkFloat: %*{"_type": "Number", "value": toFloat(v)}
  of vkInt:
    if abs(toFloat(v)) >= 9007199254740992.0: return nil
    %*{"_type": "Number", "value": int(toFloat(v))}
  of vkToken: %*{"_type": "Symbol", "name": v.tok}
  of vkStr: %*{"_type": "StringLiteral", "value": v.s, "text": true}
  else: nil

proc withValues(rt: Runtime; j: JsonNode; sc, inner: Scope): JsonNode =
  if j.isNil: return j
  case j.kind
  of JArray:
    result = newJArray()
    for x in j: result.add rt.withValues(x, sc, inner)
  of JObject:
    let t = jt(j)
    if t in ["Symbol", "StyledVar"]:
      let v = givenValue(inner, extractJsonName(j))
      let lit = if v.isNil: nil else: valueJson(unflag(v))
      return (if lit.isNil: j else: lit)
    result = newJObject()
    if t == "RelOp" and aboutTokens(j):
      for k, x in j: result[k] = x
      for side in ["left", "right"]:
        let u = unwrapParensJ(j{side})
        if jt(u) in ["RelOp", "Cardinality"]: result[side] = rt.withValues(u, sc, inner)
        elif not aboutTokens(%*{"_type": "RelOp", "left": u, "right": nil}):
          let v = rt.eval(conv(u), sc)
          result[side] = if v.isNumeric: valueJson(v)
                         else: %*{"_type": "StringLiteral", "value": "", "text": true}
      return
    for k, x in j: result[k] = rt.withValues(x, sc, inner)
  else: result = j

proc tokenFits(rt: Runtime; c: TCtx; tok: string; j0: JsonNode; neg: bool; sc: Scope): bool =
  let j = unwrapParensJ(j0)
  if jt(j) == "Bullet": return permissiveTok(c, tok) != neg
  let rows = rt.describedAs.getOrDefault(tok)
  if rows.len == 0 and jt(j) notin ["Not", "LogicOp"]: return neg
  for w in rows:
    if jop(w) == (if neg: "\\notin" else: "\\in") and $unwrapParensJ(oneMerge(w{"right"})) == $j: return true
  case jt(j)
  of "Not": rt.tokenFits(c, tok, j{"expr"}, not neg, sc)
  of "LogicOp":
    template l: bool = rt.tokenFits(c, tok, j{"left"}, neg, sc)
    template r: bool = rt.tokenFits(c, tok, j{"right"}, neg, sc)
    case jop(j)
    of "\\land": (if neg: l or r else: l and r)
    of "\\lor": (if neg: l and r else: l or r)
    else: false
  of "RelOp":
    let t = c.te.counts.getOrDefault(cast[pointer](j))
    if t.isNil or t.kind != trCharCount or t.lbounds.len > 0: return false
    let range = countRange(c, tok)
    if range.lo > range.hi: return false
    if neg: return firstHeld(t.cbounds, min(range.lo, 1), range.hi) < 0
    for b in t.cbounds:
      let fails = case b.op
                  of "<": (op: "\\geq", n: b.n)
                  of ">": (op: "\\leq", n: b.n)
                  of "\\leq", "\\le": (op: ">", n: b.n)
                  of "\\geq", "\\ge": (op: "<", n: b.n)
                  of "=": (op: "\\neq", n: b.n)
                  else: (op: "=", n: b.n)
      if firstHeld(@[fails], range.lo, range.hi) >= 0: return false
    true
  of "Finv", "Set": false
  else:
    if isMark(j): return rt.saidShared(tok, j) != neg
    if not neg: return rt.describedIn(newToken(tok), rt.descValue(j, sc))
    let classes = getContentTraits(c.te, tok)
    jt(j) == "StringLiteral" and j{"text"}.getBool and classes.len == 1 and
      not typeFull(j{"value"}.getStr, classes[0])

proc plainIn(rt: Runtime; n: Node; j: JsonNode; neg: bool; sc: Scope; held = true): Value =
  rt.eval(Node(kind: nRel, rop: (if neg: roNotIn else: roIn), ropText: (if neg: "\\notin" else: "\\in"),
               inBrackets: n.inBrackets, held: held)
            .withKids(n.kids[0], conv(j)), sc)

proc isSome(v, all: Value): bool =
  if memberOf(roIn, v, all).toBool: return true
  if v.kind != vkList or v.items.len == 0: return false
  var at = 0
  for e in all.items:
    if at < v.items.len and memberOf(roIn, v.items[at], newList(@[e])).toBool: inc at
  at == v.items.len

proc givenFits(rt: Runtime; c: TCtx; n: Node; v: Value; j0: JsonNode; neg: bool; sc: Scope): bool

var holding {.threadvar.}: seq[string]

proc tokenHolds(rt: Runtime; c: TCtx; n: Node; v: Value; tok: string; sc: Scope): bool =
  if tok in holding or not definedTok(c, tok): return false
  holding.add tok
  defer: discard holding.pop
  for w in rt.describedAs.getOrDefault(tok):
    let r = w{"right"}
    if jt(w) != "RelOp" or extractJsonName(w{"left"}) != tok: return false
    let ok = case jop(w)
             of "\\in", "\\notin": rt.givenFits(c, n, v, oneMerge(r), jop(w) == "\\notin", sc)
             of "=", "\\neq": sameValue(v, rt.eval(conv(r), sc)) == (jop(w) == "=")
             else: false
    if not ok: return false
  true

proc givenFits(rt: Runtime; c: TCtx; n: Node; v: Value; j0: JsonNode; neg: bool; sc: Scope): bool =
  let j = unwrapParensJ(j0)
  let written = v.kind in {vkStr, vkInt} or v.kind == vkFloat and finiteNum(v)
  template side(k: string; no: bool): bool = rt.givenFits(c, n, v, j{k}, no, sc)
  template whole: bool =
    (if written: itemHolds(c, Trait(kind: trMember, mj: j, neg: neg), textOf(v), v.isNumeric) else: neg)
  if isMark(j): return aboutMark notin sharing or markHolds(j) != neg
  case jt(j)
  of "Bullet": true
  of "SomeOf": isSome(v, rt.descValue(j, sc)) != neg
  of "Not": side("expr", not neg)
  of "LogicOp":
    case jop(j)
    of "\\land": (if neg: side("left", true) or side("right", true) else: side("left", false) and side("right", false))
    of "\\lor": (if neg: side("left", true) and side("right", true) else: side("left", false) or side("right", false))
    of "\\oplus": (side("left", false) and side("right", not neg)) or (side("left", true) and side("right", neg))
    else: whole
  of "RelOp", "Finv": whole
  of "StringLiteral":
    if not j{"text"}.getBool and j{"value"}.getStr in textClasses:
      (written and typeFull(textOf(v), j{"value"}.getStr)) != neg
    else: rt.plainIn(n, j, neg, sc).toBool
  of "Symbol", "StyledVar":
    let w = rt.eval(conv(j), sc)
    if w.kind != vkToken: return rt.plainIn(n, j, neg, sc).toBool
    if not written: return rt.tokenHolds(c, n, v, w.tok, sc) != neg
    let text = textOf(v)
    (typedCapture(c.te, text, w.tok).isNumeric == v.isNumeric and validateCapture(c, text, w.tok)) != neg
  else: rt.plainIn(n, j, neg, sc).toBool

proc describedAsIn*(rt: Runtime; n: Node; sc: Scope): Value =
  let was = wholeOnly
  wholeOnly = true
  defer: wholeOnly = was
  let neg = n.rop == roNotIn
  var kid = n.kids[0]
  while kid.kind == nParens: kid = kid.kids[0]
  let name = case kid.kind
             of nSym: kid.sym
             of nStyled: "\\" & kid.style & "{" & kid.sname & "}"
             else: ""
  let wasMark = aboutMark
  aboutMark = name
  defer: aboutMark = wasMark
  if not isTokenName(rt.traits, name):
    if aboutTokens(n.descJ): return newBool(neg)
    if not namesSome(n.descJ): return rt.plainIn(n, n.descJ, neg, sc, n.held)
  let v = unflag(rt.eval(kid, sc))
  let raw = sc.lookup(lenKey(name))
  if name.len == 0 or not isTokenName(rt.traits, name) or
     (raw.isNil and v.kind notin {vkStr, vkInt, vkFloat, vkToken}):
    var c = rt.tctx(sc)
    c.te = newTraitEnv(rt.traits)
    return newBool(rt.givenFits(c, n, v, oneMerge(rt.withValues(n.descJ, sc, sc)), neg, sc))
  var inner = sc
  if raw.isNil and neg:
    inner = newScope(rt.globals)
    var s = sc
    while s != nil and not s.isGlobal:
      for k, x in s.vars:
        if k in inner.vars: continue
        let may = k != name and x != nil and unflag(x).kind in {vkStr, vkInt, vkFloat} and
                  isTokenName(rt.traits, k) and rt.traits.lookupTraits(k).isSome
        inner.define(k, if may: newToken(k) else: x)
      s = s.parent
  var c = rt.tctx(inner)
  c.te = newTraitEnv(rt.traits)
  let j = rt.withValues(n.descJ, sc, inner)
  let mj = countsIn(c.te, exprText(kid), oneMerge(j), c.evalJ)
  if raw != nil:
    return newBool(itemHolds(c, Trait(kind: trMember, mj: mj, neg: neg, marks: holdsMark(mj)), raw.s, numberToken(rt.traits, name)))
  if v.kind != vkToken: return newBool(rt.givenFits(c, n, v, mj, neg, inner))
  let p = possibleTexts(c, v.tok)
  if not p.told or holdsBullet(mj): return newBool(rt.tokenFits(c, v.tok, mj, neg, inner))
  for x in p.texts:
    let local = newScope(inner)
    local.define(name, newStr(x))
    if not rt.givenFits(c, n, newStr(x), mj, neg, local): return newBool(false)
  newBool(p.texts.len > 0)

proc inPlaceTemplate*(rt: Runtime; n: Node; sc: Scope): Value =
  result = rt.templateValue(n, sc)
  result.templateName = noNameTemplate

proc describe*(rt: Runtime; j: JsonNode) =
  let g = rt.globals
  var params: seq[string]
  for p in j{"params"}.getElems: params.add p.getStr
  let evalJson = proc (x: JsonNode): Value =
    var local = g
    proc walk(y: JsonNode) =
      if y.isNil: return
      case y.kind
      of JObject:
        let t = y{"_type"}.getStr
        if t in ["Symbol", "StyledVar"]:
          let nm = if t == "StyledVar": "\\" & y{"style"}.getStr & "{" & y{"name"}.getStr & "}"
                   else: y{"name"}.getStr
          if (nm in rt.traits.tokenNames or nm in params) and g.vars.getOrDefault(nm, nil).isNil:
            if local == g: local = newScope(g)
            local.define(nm, newToken(nm))
        for k, v in y: walk(v)
      of JArray:
        for v in y: walk(v)
      else: discard
    walk(x)
    rt.eval(conv(x), local)
  let name = j["name"].getStr
  let w = j{"trait"}
  var conditional: seq[JsonNode]
  proc addRow(row0: JsonNode) =
    var row = row0
    while row != nil and row.kind == JObject and row{"_type"}.getStr == "Parens" and
          row.hasKey("expr"):
      row = row["expr"]
    if row.isNil or row.kind != JObject: return
    if row{"_type"}.getStr == "DirectedEdge" and row{"op"}.getStr == "\\mapsto":
      conditional.add row
      return
    if row{"_type"}.getStr != "RelOp": return
    let l = row{"left"}
    if l.isNil or l.kind != JObject or l{"_type"}.getStr notin ["Symbol", "StyledVar"]: return
    rt.describedAs.mgetOrPut(extractJsonName(l), @[]).add row
  if not rt.describedAs.isNil and w != nil and w.kind == JObject:
    if w{"_type"}.getStr != "Constraints":
      rt.describedAs.mgetOrPut(name, @[]).add w
    else:
      for row0 in w{"statements"}: addRow(row0)
  processDescribe(rt.traits, j, evalJson)
  while conditional.len > 0:
    let rows = conditional
    conditional = @[]
    for row in rows:
      let rc = rowCondition(rt.traits, row, params, evalJson)
      if rc.holds: addRow(rc.inner)
  for nm in ownTokens(j) & name:
    if nm == name or g.vars.getOrDefault(nm, nil).isNil: g.define(nm, newToken(nm))
  if j{"evaluator"}.getBool:
    if not rt.evaluators.isNil: rt.evaluators[name] = true

proc argText(n: Node; k: int): string =
  if n != nil and k < n.kids.len and n.kids[k] != nil:
    let t = exprText(n.kids[k])
    if t.len <= 80: return t
  "argument " & $(k + 1)

proc argIs(n: Node; k: int; v: Value): string =
  let a = if n != nil and k < n.kids.len: n.kids[k] else: nil
  if a != nil and a.kind in {nNum, nStr}: "it is " & kindText(v)
  else: argText(n, k) & " is " & kindText(v)

proc requireTemplate(fn: string; v: Value; n: Node) =
  let written = argText(n, 1)
  if v.kind != vkList or not v.isTemplate:
    failOutput(fn & "'s second argument must be a template (text and tokens, \\textrm{..}), but " &
               argIs(n, 1, v) & ".")
  if v.items.len == 0:
    failOutput(fn & "'s second argument, " & written & ", is an empty template: it has no text " &
               "and no tokens to match.")
  for it in v.items:
    if it.kind notin {vkStr, vkToken}:
      failOutput(fn & "'s second argument must be a template (text and tokens, \\textrm{..}), but " &
                 written & " holds " & kindText(it) & ".")

proc scanBuiltin(rt: Runtime; name: string; args: seq[Value]; power, base: Value;
                 sc: Scope; n: Node): Value =
  if args.len != 2:
    failOutput(name & " takes two arguments, the text and a template, but was given " &
               $args.len & ".")
  if args[0].kind != vkStr:
    failOutput(name & "'s first argument must be a string (the text to scan), but " &
               argIs(n, 0, args[0]) & ".")
  requireTemplate(name, args[1], n)
  var sub, sup = 0
  if power != nil or base != nil:
    if power.isNil:
      failOutput(name & "_{" & $base & "} gives a window's step but not its pass: " &
                 "a window is written " & name & "_{step}^{pass}, each pass taking the " &
                 "matches that start in its pass characters and the next pass starting " &
                 "step characters after the one before.")
    if power.kind != vkInt or cmpNum(power, newInt(1)) < 0:
      failOutput("The pass of " & name & "'s window (its superscript, how many characters " &
                 "of the text each pass looks for matches starting in) must be an int of " &
                 "at least 1, but it is " & kindText(power) & ".")
    sup = int(power.toInt)
    sub = sup
    if base != nil:
      if base.kind != vkInt or cmpNum(base, newInt(1)) < 0 or cmpNum(base, power) > 0:
        failOutput("The step of " & name & "'s window (its subscript, how many characters " &
                   "after the start of a pass the next pass starts) must be an int from 1 " &
                   "to its pass (" & $power & "), so that no character is left out of " &
                   "every pass, but it is " & kindText(base) & ".")
      sub = int(base.toInt)
  let c = rt.tctx(sc)
  if name == "\\operatorname{scan}": return scanText(c, args[0].s, args[1].items, sub, sup, argText(n, 1))
  return revscanText(c, args[0].s, args[1].items, sub, sup)

proc translateBuiltin(rt: Runtime; args: seq[Value]; sc: Scope; n: Node): Value =
  if args.len != 2:
    failOutput("\\operatorname{translate} takes two arguments, a row (or a single value) and a template, " &
               "but was given " & $args.len & ".")
  requireTemplate("\\operatorname{translate}", args[1], n)
  let row = if args[0].isList: args[0].items else: @[args[0]]
  for el in row:
    if el.templateIn != nil:
      failOutput(templateAsText("\\operatorname{translate} puts texts and numbers in place of a template's tokens",
                                el.templateIn.shownTemplate))
    if el != nil and el.kind == vkList:
      failOutput("\\operatorname{translate}'s first argument must be one row (a value for each token of the " &
                 "template) or a single value, but " & argText(n, 0) & " holds a list, so it " &
                 "is a list of rows: translate each row, in \\lbrace ... \\rbrace.")
  var toks = 0
  for it in args[1].items:
    if it.kind == vkToken: inc toks
  if row.len != toks:
    failOutput("\\operatorname{translate}: " & argText(n, 0) & " has " & $row.len &
               (if row.len == 1: " value" else: " values") & ", but the template " &
               argText(n, 1) & " has " & $toks & (if toks == 1: " token" else: " tokens") &
               " to fill: one value for each token, in order.")
  return translateRow(rt.tctx(sc), row, args[1].items)

proc mentionsToken(rt: Runtime; n: Node): bool =
  if n.isNil: return false
  case n.kind
  of nStyled:
    if n.style == "mathtt": return true
    if ("\\" & n.style & "{" & n.sname & "}") in rt.traits.tokenNames: return true
  of nSym:
    if n.sym in rt.traits.tokenNames: return true
  else: discard
  for k in n.kids:
    if rt.mentionsToken(k): return true
  false

proc evalHooks(rt: Runtime; sc: Scope): EvalHooks =
  let s = sc
  var convCache = initTable[pointer, Node]()
  result.evalAction = proc (ast: JsonNode; caps: seq[(string, Value)]): Value =
    let local = newScope(s)
    for (nm, v) in caps: local.define(nm, v)
    let key = cast[pointer](ast)
    var node = convCache.getOrDefault(key, nil)
    if node.isNil:
      node = conv(ast)
      convCache[key] = node
    rt.withStmt(node, local, proc (): Value = rt.eval(node, local))
  result.evalOnce = proc (ast: JsonNode; caps: seq[(string, Value)]): Value =
    let local = newScope(s)
    for (nm, v) in caps: local.define(nm, v)
    let node = conv(ast)
    rt.withStmt(node, local, proc (): Value = rt.eval(node, local))
  result.rec = rt.evalRec

proc evalBuiltin(rt: Runtime; name: string; args: seq[Value]; sc: Scope; n: Node): Value =
  let c = rt.tctx(sc)
  if args.len != 2:
    failOutput(name & " takes two arguments, an evaluator's name and the text, but was given " &
               $args.len & ".")
  if args[0].kind != vkToken or rt.evaluators.isNil or args[0].tok notin rt.evaluators:
    failOutput(name & "'s first argument must be an evaluator (a table of rewrite rules " &
               "written in an evaluator: section), but " &
               (if args[0].kind in {vkToken, vkList}: argText(n, 0) & " is not one" else: argIs(n, 0, args[0])) & ".")
  if args[1].kind != vkStr:
    failOutput(name & "'s second argument must be a string (the text to rewrite), but " &
               argIs(n, 1, args[1]) & ".")
  let descName = args[0].tok
  let input = args[1].s
  if name != "\\operatorname{evalrec}": return rewriteEval(c, rt.evalHooks(sc), descName, input)
  let rec = EvalRec()
  rt.evalRec = rec
  let finalV = rewriteEval(c, rt.evalHooks(sc), descName, input)
  rt.evalRec = nil
  newList(@[finalV, newList(rec.caps), newList(rec.after), newList(rec.acts)])

proc checkBuiltin(rt: Runtime; args: seq[Value]; sc: Scope; n: Node): Value =
  let c = rt.tctx(sc)
  var params: seq[string]
  var lines: seq[JsonNode]
  proc takeTraits(ts: seq[Trait]) =
    for t in ts:
      if t.kind == trParams:
        for p in t.params: params.add p
      elif t.kind == trRow: lines.add t.j
  if args.len < 2:
    failOutput("\\operatorname{check} takes a table and one or more lists of values for the names above the table's \\hline, " &
        "\\operatorname{check}(TABLE, (VALUE, ..)), but was given " & $args.len & " argument" &
               (if args.len == 1: "" else: "s") & ".")
  if args[0].kind != vkToken:
    failOutput("check's first argument must be a table of a describe: section, NAME \\colonequals " &
        "\\begin{tabular}{|l} NAMES \\\\ \\hline ROWS \\end{tabular}, but " &
               argIs(n, 0, args[0]) & ".")
  let tr = c.te.lookupTraits(args[0].tok)
  if tr.isNone:
    failOutput("check's first argument must be a table of a describe: section, NAME \\colonequals " &
        "\\begin{tabular}{|l} NAMES \\\\ \\hline ROWS \\end{tabular}, but " & argText(n, 0) & " is not one.")
  takeTraits(tr.get)
  if params.len == 0:
    failOutput("\\operatorname{check}: " & argText(n, 0) & " has no names above an \\hline (NAME, NAME \\\\ \\hline, then its " &
        "rows), so there is nothing to give the values to.")
  if lines.len == 0:
    failOutput("\\operatorname{check}: " & argText(n, 0) & " has no rows to check.")
  var nodes: seq[Node]
  proc asRows(j: JsonNode; values: seq[string]): JsonNode =
    if j.isNil: return j
    case j.kind
    of JObject:
      var inValues = values
      if jt(j) == "TypedAs":
        for b in j{"bindings"}.getElems:
          if b{"type"}.getStr != tokenRole: inValues.add extractJsonName(b{"name"})
      result = newJObject()
      for k, x in j: result[k] = asRows(x, inValues)
      let l = unwrapParensJ(j{"left"})
      if jt(j) == "RelOp" and jop(j) in ["\\in", "\\notin"] and jt(l) in ["Symbol", "StyledVar"]:
        let nm = extractJsonName(l)
        let r = unwrapParensJ(j{"right"})
        if isTokenName(rt.traits, nm) and nm notin values and
           (jop(j) == "\\notin" or jt(r) in ["LogicOp", "Not"] or isMark(r) or
            (jt(r) in ["Symbol", "StyledVar"] and extractJsonName(r) notin params and
             isTokenName(rt.traits, extractJsonName(r)))):
          result["capture"] = %true
        if nm in params: result["held"] = %true
    of JArray:
      result = newJArray()
      for x in j: result.add asRows(x, values)
    else: result = j
  for j in lines: nodes.add conv(asRows(j, @[]))
  let marked = if lines.anyIt(holdsMark(it)): params.filterIt(isTokenName(rt.traits, it)) else: @[]
  var res: seq[Value]
  for k in 1 ..< args.len:
    let vs = if params.len == 1: @[args[k]]
             elif args[k].isList: args[k].items
             else: @[args[k]]
    if vs.len != params.len:
      failOutput("\\operatorname{check}: " & argText(n, k) & " gives " & $vs.len & " value" &
                 (if vs.len == 1: "" else: "s") & ", but " & argText(n, 0) & " has " & $params.len & (if params.len == 1: " " &
                     "name" else: " names") & " above its \\hline (" & params.join(", ") & ").")
    let local = newScope(rt.globals)
    for i, p in params: local.define(p, vs[i])
    proc rowsHold(): bool =
      result = true
      for idx, node in nodes:
        var r = rt.withStmt(node, local, proc (): Value = rt.evalMaybe(node, local))
        if isNothing(r): continue
        r = asStatement(r)
        if r.kind != vkBool:
          failOutput("\\operatorname{check}: row " & $(idx + 1) & " of " & argText(n, 0) & ", " &
                     exprText(node) & ", is " & kindText(r) & " for " & argText(n, k) &
                     ", not true or false: each row of a table that check uses is a statement.")
        if not r.b: result = false
    proc someSharing(at: int): bool =
      if at == marked.len: return rowsHold()
      for s in sharings:
        sharing[marked[at]] = s
        result = someSharing(at + 1)
        sharing.del marked[at]
        if result: return
    res.add newBool(someSharing(0))
  newList(res)
