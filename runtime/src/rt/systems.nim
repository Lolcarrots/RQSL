const sysSpotSym = "\\systemTargetSpots"

proc sysTokenName(j: JsonNode): string =
  if j.isNil or j.kind != JObject: return ""
  case j{"_type"}.getStr
  of "StyledVar":
    if j{"style"}.getStr in ["small", "underparen", "underbrack", "overbrack", "underbrace", "textit"]:
      return ""
    "\\" & j{"style"}.getStr & "{" & j{"name"}.getStr & "}"
  of "Symbol": j{"name"}.getStr
  else: ""

proc sysTargetBase(j: JsonNode): JsonNode =
  if j.isNil or j.kind != JObject: return nil
  case j{"_type"}.getStr
  of "StyledVar", "Symbol": j
  of "IndexAccess", "Subscript", "MultiAccess", "SpawnAccess": sysTargetBase(j{"base"})
  else: nil

proc sysCheckMembers(j: JsonNode; spawnsOf: Table[string, int]; sysName: string) =
  if j.isNil: return
  case j.kind
  of JObject:
    let t = j{"_type"}.getStr
    if t in ["IndexAccess", "Subscript", "MultiAccess", "SpawnAccess"]:
      let tok = sysTokenName(j{"base"})
      if tok.len > 0:
        if t == "SpawnAccess" and tok notin spawnsOf:
          fail("System " & sysName & ": \\underbrace{..} is a spawn of an originator token, and " &
               tok & " is not one (a list's position is \\small{..}).")
        if t == "SpawnAccess" and jt(j{"spawn"}) == "Number" and j{"spawn"}{"value"}.getFloat > float(spawnsOf[tok]):
          fail("System " & sysName & ": " & tok & "_{\\underbrace{" & $j{"spawn"}{"value"} & "}} is past the last of " & tok &
               "'s spawns: " & tok & "_{\\circ N} gives it " & $spawnsOf[tok] & ".")
        let isLabel = t == "Subscript" and j{"subscript"} != nil and
                      j{"subscript"}.kind == JObject and j{"subscript"}{"_type"}.getStr == "StringLiteral"
        if isLabel:
          fail("System " & sysName & ": " & tok & "_{\\text{" & j{"subscript"}{"value"}.getStr & "}}: a subscript " &
               "does not name anything; a spawn is written by its position, " & tok &
               "_{\\underbrace{spawn}} or " & tok & "_{\\underbrace{2}}.")
        if t != "SpawnAccess" and tok in spawnsOf:
          fail("System " & sysName & ": " & tok & " is an originator, and a spawn of one is " &
               "written \\underbrace{..}: " & tok & "_{\\underbrace{spawn}} or " & tok &
               "_{\\underbrace{1}}; \\small is for lists, not tokens.")
    for k, v in j: sysCheckMembers(v, spawnsOf, sysName)
  of JArray:
    for v in j: sysCheckMembers(v, spawnsOf, sysName)
  else: discard

proc sysNamesIn(j: JsonNode; acc: var seq[string]) =
  if j.isNil: return
  case j.kind
  of JObject:
    case j{"_type"}.getStr
    of "StyledVar":
      let nm = sysTokenName(j)
      if nm.len > 0 and nm notin acc: acc.add nm
      return
    of "Symbol":
      let nm = j{"name"}.getStr
      if nm notin acc: acc.add nm
      return
    else: discard
    for k, v in j: sysNamesIn(v, acc)
  of JArray:
    for v in j: sysNamesIn(v, acc)
  else: discard

proc processSystemDef*(rt: Runtime; st: Stmt) =
  let name = st.sysName
  let j = st.sysJson
  var sd: SysDef
  var spawnsOf = initTable[string, int]()
  for h in elemsOfJ(j{"header"}):
    var tok = SysToken(name: h{"token"}.getStr)
    if "Float" notin getContentTraits(rt.traits, tok.name):
      fail("System " & name & ": " & tok.name & " is one of its tokens, so it must " &
           "be described as a float: " & tok.name & " \\in \\textsf{Float}.")
    let lj = h{"labels"}
    let hasSpawns = lj != nil and lj.kind != JNull
    let orig = "Originator" in traitStrs(rt.traits, tok.name)
    if hasSpawns and not orig:
      fail("System " & name & ": " & tok.name & " is given spawns (" & tok.name & "_{\\circ N}), " &
           "so it must be described as an originator: " & tok.name & " \\in \\textsf{Originator}.")
    if orig and not hasSpawns:
      fail("System " & name & ": " & tok.name & " is described as an originator, so the token " &
           "line gives it its spawns: " & tok.name & "_{\\circ N}, N how many.")
    if hasSpawns:
      let cn = conv(lj)
      let cv = rt.withStmt(cn, rt.globals, proc (): Value = rt.eval(cn, rt.globals))
      if cv.isNil or cv.kind != vkInt or cv.toInt < 1:
        fail("System " & name & ": " & tok.name & "_{\\circ N} gives it N spawns, N a whole number " &
             "of at least 1; got " & (if cv.isNil: "nothing" else: kindText(cv)) & ".")
      tok.family = true
      tok.count = int(cv.toInt)
      spawnsOf[tok.name] = tok.count
    sd.tokens.add tok
  var tokNames: seq[string]
  for t in sd.tokens: tokNames.add t.name
  var hasRow = newSeq[bool](sd.tokens.len)
  for r in elemsOfJ(j{"rows"}):
    sysCheckMembers(r{"target"}, spawnsOf, name)
    sysCheckMembers(r{"rate"}, spawnsOf, name)
    let tj = r{"target"}
    let nm = sysTokenName(sysTargetBase(tj))
    let ti = tokNames.find(nm)
    if ti < 0:
      fail("System " & name & ": a row adds to " & nm & ", which is not in its token line.")
    hasRow[ti] = true
    let bare = tj{"_type"}.getStr in ["StyledVar", "Symbol"]
    if bare and sd.tokens[ti].family:
      fail("System " & name & ": " & nm & " is an originator, so each of its rows must say which spawn it adds to, e.g. " &
           nm & "_{\\underbrace{spawn}}^{\\prime}.")
    if not bare and not sd.tokens[ti].family:
      fail("System " & name & ": " & nm & " is a single token, but a row indexes " &
           "it (" & writtenOf(conv(tj)) & ").")
    var used: seq[string]
    sysNamesIn(tj, used)
    sysNamesIn(r{"rate"}, used)
    for u in used:
      let bound = rt.globals.lookup(u)
      let isValue = bound != nil and bound.kind != vkToken
      if u notin tokNames and not isValue and "Float" in getContentTraits(rt.traits, u):
        fail("System " & name & " uses the token " & u & ", which is not in its token line.")
    sd.rows.add SysRow(target: conv(tj), rate: conv(r{"rate"}), targetJson: tj)
  if sd.rows.len == 0: fail("System " & name & " has no rows.")
  for ti, t in sd.tokens:
    if not hasRow[ti]:
      fail("System " & name & ": " & t.name & " is in its token line, but no row " &
           "gives it a rate.")
  rt.systems[name] = sd
  if traceOn: traceRead("define", name)

proc sysRetarget(n: Node; tok = -1): Node =
  if n.isNil: return nil
  case n.kind
  of nSym, nStyled: Node(kind: nSym, sym: (if tok < 0: sysSpotSym else: sysSpotSym & $tok))
  of nIndex, nAccess:
    var c: Node
    new(c)
    c[] = n[]
    c.kids = n.kids
    c.kids[0] = sysRetarget(n.kids[0], tok)
    c
  of nParens:
    sysRetarget(n.kids[0], tok)
  else:
    fail("A fault in rqsl, not in the program: the token of a system's row, " & writtenOf(n) & ", was not read as " &
        "one.")

proc evalSystemCall(rt: Runtime; name: string; n: Node; sc: Scope): Value =
  let sd = rt.systems[name]
  if n.kids.len != 2: fail(howRun(name))
  var solver = "Radau"
  if n.base != nil:
    let b = n.base
    if b.kind == nSym and b.sym.startsWith("\\texttt{") and b.sym.endsWith("}"):
      solver = b.sym["\\texttt{".len .. ^2]
    else:
      fail("System " & name & ": the solver is named in the subscript as " &
           "\\texttt{Radau}, \\texttt{DOP853} or \\texttt{RK4}.")
  if solver notin ["Radau", "RK4", "DOP853"]:
    fail("System " & name & ": unknown solver \\texttt{" & solver &
         "}; the solvers are \\texttt{Radau}, \\texttt{DOP853} and \\texttt{RK4}.")
  var rtol = 1e-10
  var atol = 1e-12
  if n.power != nil:
    if solver == "RK4":
      fail("System " & name & ": \\texttt{RK4} takes fixed steps (one per gap " &
           "in the times), so it has no tolerances to give.")
    let tv = rt.eval(n.power, sc)
    var good = tv != nil and tv.isList and not tv.isMat and tv.items.len == 2 and
               tv.items[0].kind in {vkInt, vkFloat} and tv.items[1].kind in {vkInt, vkFloat}
    if good:
      rtol = fOf(tv.items[0])
      atol = fOf(tv.items[1])
      good = rtol > 0.0 and atol > 0.0
    if not good:
      fail("System " & name & ": the superscript gives the tolerances as " &
           "(relative, absolute), both positive, e.g. ^{(10^{-10}, 10^{-12})}.")
  var startNode = n.kids[0]
  while startNode != nil and startNode.kind == nParens: startNode = startNode.kids[0]
  var entries: seq[Node]
  if startNode != nil and startNode.kind == nTuple: entries = startNode.kids
  elif startNode != nil: entries = @[startNode]
  var starts = newSeq[Value](sd.tokens.len)
  proc tokName(x: Node): string =
    if x.isNil: return ""
    case x.kind
    of nStyled:
      if x.style in ["small", "underparen", "underbrack", "overbrack", "underbrace", "textit"]: ""
      else: "\\" & x.style & "{" & x.sname & "}"
    of nSym: x.sym
    else: ""
  for e in entries:
    var ent = e
    while ent != nil and ent.kind == nParens: ent = ent.kids[0]
    if ent.isNil or ent.kind != nRel or ent.ropText != "=" or tokName(ent.kids[0]).len == 0:
      fail("System " & name & ": each starting value is written TOKEN = VALUE; got " &
           writtenOf(e) & ".")
    let nm = tokName(ent.kids[0])
    var ti = -1
    for i, t in sd.tokens:
      if t.name == nm: ti = i
    if ti < 0: fail("System " & name & ": " & nm & " is not one of its tokens.")
    if starts[ti] != nil: fail("System " & name & ": " & nm & " is given a starting value twice.")
    starts[ti] = rt.eval(ent.kids[1], sc)
  type SysTok = tuple[name: string, off, count: int, family: bool]
  var toks: seq[SysTok]
  var y0: seq[float64]
  for ti, t in sd.tokens:
    let v = starts[ti]
    if v.isNil: fail("System " & name & ": " & t.name & " has no starting value.")
    if t.family:
      var good = v.isList and not v.isMat and v.items.len == t.count
      if good:
        for x in v.items:
          if x.isNil or x.kind notin {vkInt, vkFloat}: good = false
      if not good:
        fail("System " & name & ": " & t.name & " has " & $t.count &
             " members, so it starts from a list of " & $t.count & " numbers; got " & $v & ".")
      toks.add (name: t.name, off: y0.len, count: t.count, family: true)
      for x in v.items: y0.add fOf(x)
    else:
      if v.kind notin {vkInt, vkFloat}:
        fail("System " & name & ": " & t.name & " starts from a number; got " & $v & ".")
      toks.add (name: t.name, off: y0.len, count: 1, family: false)
      y0.add fOf(v)
  var rowTok = newSeq[int](sd.rows.len)
  for ri, row in sd.rows:
    let nm = sysTokenName(sysTargetBase(row.targetJson))
    for i, t in toks:
      if t.name == nm: rowTok[ri] = i
  let tv = rt.eval(n.kids[1], sc)
  var times: seq[float64]
  var timesOk = tv != nil and tv.isList and not tv.isMat and tv.items.len > 0
  if timesOk:
    for x in tv.items:
      if x.isNil or x.kind notin {vkInt, vkFloat}:
        timesOk = false
        break
      times.add fOf(x)
  if not timesOk:
    fail("System " & name & ": the times must be a non-empty list of numbers, " &
         "e.g. (0, 1, 2.5); got " & (if tv.isNil: "nothing" else: $tv) & ".")
  for t in times:
    if abs(t) == Inf: fail("System " & name & ": its times are finite; one is " & $t & ".")
  for i in 1 ..< times.len:
    if not (times[i] > times[i - 1]):
      fail("System " & name & ": the times must increase; " & $times[i] &
           " comes after " & $times[i - 1] & ".")
  var spotVals = newSeq[Value](toks.len)
  for ti, t in toks:
    if t.family:
      var spots: seq[Value]
      for k in 1 .. t.count: spots.add newInt(k)
      spotVals[ti] = newList(spots)
    else:
      spotVals[ti] = newInt(1)
  var retargets: seq[Node]
  var hasPh = newSeq[bool](sd.rows.len)
  var table = Node(kind: nTuple)
  for ri, row in sd.rows:
    retargets.add sysRetarget(row.target, rowTok[ri])
    hasPh[ri] = phNames(row.target).len + phNames(row.rate).len > 0
    table.kids.add retargets[ri]
    table.kids.add row.rate
  proc tokenValue(t: SysTok; y: seq[float64]): Value =
    if t.family:
      var xs: seq[Value]
      for k in 0 ..< t.count: xs.add newFloat(y[t.off + k])
      return newList(xs)
    newFloat(y[t.off])
  proc rates(y: seq[float64]): seq[float64] =
    if y.anyIt(it != it): return newSeqWith(y.len, NaN)
    result = newSeq[float64](y.len)
    let renv = newScope(rt.globals)
    for t in toks: renv.define(t.name, tokenValue(t, y))
    for ti in 0 ..< toks.len: renv.define(sysSpotSym & $ti, spotVals[ti])
    rt.stmt = StmtCtx(root: table, scope: renv)
    defer:
      rt.stmt = nil
    for ri, row in sd.rows:
      let ti = rowTok[ri]
      let slots = @[retargets[ri], row.rate]
      if hasPh[ri] and not braceClaimable(slots):
        fail("System " & name & ": a row for " & toks[ti].name & " uses a placeholder that is not a position of a list " &
            "or of a token's spawns there, or is inside a \\lbrace .. \\rbrace of its own.")
      var ranges = initTable[string, int]()
      var own = false
      for br in rt.braceRows(slots, @[], renv, ranges, own, raw = true):
        if br[0].isNil or br[1].isNil: continue
        if isHole(br[1]):
          fail("System " & name & ": a row for " & toks[ti].name & " (" &
               writtenOf(row.rate) &
               ") has no value (none or nan) at the state " & $newList(y.mapIt(newFloat(it))) & ".")
        if br[1].kind notin {vkInt, vkFloat}:
          fail("System " & name & ": a row for " & toks[ti].name & " gave " & $br[1] &
               "; a rate is a number.")
        let spot = int(fOf(br[0]))
        if spot < 1 or spot > toks[ti].count:
          fail("A fault in rqsl, not in the program: the system " & name & " used the position " & $spot & " of " & toks[ti].name & ".")
        result[toks[ti].off + spot - 1] += fOf(br[1])
  let savedStmt = rt.stmt
  rt.stmt = nil
  defer: rt.stmt = savedStmt
  type DescCheck = tuple[tok: int; node: Node; text: string]
  var checks: seq[DescCheck]
  if not rt.describedAs.isNil:
    for ti, t in toks:
      for w in rt.describedAs.getOrDefault(t.name):
        let r = w{"right"}
        if w{"_type"}.getStr == "RelOp" and w{"op"}.getStr in ["\\in", "\\notin"] and
           r != nil and r.kind == JObject and r{"_type"}.getStr == "StringLiteral" and
           not r{"text"}.getBool:
          continue
        let node = conv(w)
        var used: seq[string]
        sysNamesIn(w, used)
        for u in used:
          if u in rt.traits.tokenNames and not toks.anyIt(it.name == u):
            fail("System " & name & ": " & t.name & " is described as " & writtenOf(node) & ", and " & u &
                 " is not one of the system's tokens, so whether that holds is not known.")
        checks.add (tok: ti, node: node, text: writtenOf(node))
  proc checkState(at: float64; y: seq[float64]; start = false) =
    for c in checks:
      let t = toks[c.tok]
      for k in 0 ..< t.count:
        let v = y[t.off + k]
        let local = newScope(rt.globals)
        for other in toks:
          if other.name == t.name: local.define(t.name, newFloat(v))
          elif not other.family: local.define(other.name, newFloat(y[other.off]))
          elif k < other.count: local.define(other.name, newFloat(y[other.off + k]))
        let r = rt.eval(c.node, local)
        let who = if t.family: t.name & "_{\\underbrace{" & $(k + 1) & "}}" else: t.name
        if r.isNil or r.kind != vkBool:
          fail("System " & name & ": " & t.name & " is described as " & c.text & ", which comes to " &
               (if r.isNil: "nothing" else: $r) & " for " & who & " = " & $newFloat(v) &
               ", not true or false.")
        if not r.b:
          fail("System " & name & ": " & who & " is " & $newFloat(v) & (if start: " at the start (t = " & $newFloat(at) & ")"
                                            else: " at t = " & $newFloat(at)) &
               ", which its description " & c.text & " does not allow (what a token is described " &
               "as holds at the start and after every step the solver takes" &
               (if t.family: "; each spawn holds its originator's" else: "") & ").")
  var hook: StepHook = nil
  if checks.len > 0:
    checkState(times[0], y0, start = true)
    hook = proc (at: float64; y: seq[float64]) = checkState(at, y)
  let states = if solver == "RK4": systemRK4(rates, y0, times, name, hook)
               elif solver == "DOP853": systemDop853(rates, y0, times, rtol, atol, name, hook)
               else: systemRadau(rates, y0, times, rtol, atol, name, hook)
  var outRows: seq[Value]
  for y in states:
    var vals: seq[Value]
    for t in toks: vals.add tokenValue(t, y)
    outRows.add newList(vals)
  newList(outRows)
