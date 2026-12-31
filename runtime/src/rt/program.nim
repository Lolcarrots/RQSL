import std/[tables, math, strutils, os, json, sets, unicode, atomics, locks]
import values, ir, eval, num, traits, evaluators, bignum, par, rng

type
  RunResult* = object
    outputs*: seq[string]
    kinds*: seq[string]
    error*: string
    nameErrors*: seq[string]
    typeErrors*: seq[string]
    syntaxErrors*: seq[string]
    descErrors*: seq[string]

type
  StmtPlan* = object
    waits*: seq[seq[int]]
    alone*: seq[bool]
    outputs*: seq[bool]

proc graphOrder*(prog: Program): seq[int] =
  let n = prog.stmts.len
  var waiting = newSeq[int](n)
  var users = newSeq[seq[int]](n)
  for i in 0 ..< n:
    for j in prog.graph[i]:
      inc waiting[i]
      users[j].add i
  proc before(a, b: int): bool =
    let (ka, kb) = (prog.stmtKeys[a], prog.stmtKeys[b])
    if ka != kb: ka < kb else: a < b
  var ready: seq[int]
  proc push(u: int) =
    var k = ready.len
    ready.add u
    while k > 0 and before(ready[k - 1], u):
      ready[k] = ready[k - 1]
      dec k
    ready[k] = u
  for i in 0 ..< n:
    if waiting[i] == 0: push(i)
  while ready.len > 0:
    let i = ready.pop()
    result.add i
    for u in users[i]:
      dec waiting[u]
      if waiting[u] == 0: push(u)
  if result.len < n:
    var stuck: seq[string]
    for i in 0 ..< n:
      if waiting[i] > 0: stuck.add $i
    fail("the statement graph has a cycle (statements " & stuck.join(", ") & ").")

proc fileNames*(op, filename: string): seq[string] =
  let (_, base, ext) = filename.splitFile
  let full = base & ext
  let noSpace = filename.replace(" ", "")
  if op == "read_txt":
    result = @[full, base, "\\textit{" & full & "}", "\\textit{" & full.replace("_", "\\_") & "}",
               filename, "\\textit{" & filename & "}"]
  else:
    result = @[full, base, filename, "\\textit{" & filename & "}"]
  result.add @[noSpace, "\\textit{" & noSpace & "}"]

var programDir* = ""

proc inProgramDir*(filename: string): string =
  if filename.len == 0 or filename.isAbsolute or programDir.len == 0: filename
  else: programDir / filename

proc asWritten(msg, filename: string): string =
  let full = inProgramDir(filename)
  if full != filename: msg.replace(full, filename) else: msg

proc firstBadUtf8(s: string): int =
  var i = 0
  while i < s.len:
    let b = ord(s[i])
    if b < 0x80:
      inc i
      continue
    var n, lo, hi: int
    if b >= 0xC2 and b <= 0xDF: (n, lo, hi) = (1, 0x80, 0xBF)
    elif b == 0xE0: (n, lo, hi) = (2, 0xA0, 0xBF)
    elif b == 0xED: (n, lo, hi) = (2, 0x80, 0x9F)
    elif b >= 0xE1 and b <= 0xEF: (n, lo, hi) = (2, 0x80, 0xBF)
    elif b == 0xF0: (n, lo, hi) = (3, 0x90, 0xBF)
    elif b >= 0xF1 and b <= 0xF3: (n, lo, hi) = (3, 0x80, 0xBF)
    elif b == 0xF4: (n, lo, hi) = (3, 0x80, 0x8F)
    else: return i
    if i + n >= s.len or ord(s[i + 1]) < lo or ord(s[i + 1]) > hi: return i
    for k in 2 .. n:
      if ord(s[i + k]) < 0x80 or ord(s[i + k]) > 0xBF: return i
    i += n + 1
  -1

proc readFileText(filename, what: string): string =
  try: result = readFile(inProgramDir(filename))
  except IOError as e: fail("Failed to read " & what & "file '" & filename & "': " & asWritten(e.msg, filename))
  if result.startsWith("\xEF\xBB\xBF"): result = result[3 .. ^1]
  let bad = firstBadUtf8(result)
  if bad >= 0:
    fail("Failed to read " & what & "file '" & filename & "': it is not UTF-8 text (line " &
         $(result[0 ..< bad].count('\n') + 1) & ").")

proc columnsValue(columns: seq[seq[Value]]): Value =
  var cols: seq[Value]
  for c in columns: cols.add newList(c)
  newList(cols)

proc parseJsonExact(text, filename: string): Value =
  var i = 0
  proc bad(what: string) {.noreturn.} =
    var line = 1
    var col = 1
    for k in 0 ..< min(i, text.len):
      if text[k] == '\n':
        inc line
        col = 1
      else: inc col
    fail("Failed to parse JSON file '" & filename & "': " & what & " (line " & $line & ", column " &
         $col & ").")
  proc ws() =
    while i < text.len and text[i] in {' ', '\t', '\n', '\r'}: inc i
  proc lit(word: string): bool =
    if i + word.len <= text.len and text[i ..< i + word.len] == word:
      i += word.len
      return true
  proc hex4(): int =
    if i + 4 > text.len: bad("a \\u escape needs four hex digits")
    for k in 0 ..< 4:
      let c = text[i + k]
      let d = case c
              of '0'..'9': ord(c) - ord('0')
              of 'a'..'f': ord(c) - ord('a') + 10
              of 'A'..'F': ord(c) - ord('A') + 10
              else: bad("a \\u escape needs four hex digits")
      result = result * 16 + d
    i += 4
  proc str(): string =
    inc i
    while true:
      if i >= text.len: bad("a string is never closed")
      let c = text[i]
      if c == '"':
        inc i
        return
      if c == '\\':
        inc i
        if i >= text.len: bad("a string is never closed")
        let e = text[i]
        inc i
        case e
        of '"': result.add '"'
        of '\\': result.add '\\'
        of '/': result.add '/'
        of 'b': result.add '\b'
        of 'f': result.add '\f'
        of 'n': result.add '\n'
        of 'r': result.add '\r'
        of 't': result.add '\t'
        of 'u':
          var cp = hex4()
          if cp >= 0xD800 and cp <= 0xDBFF and i + 1 < text.len and text[i] == '\\' and
             text[i + 1] == 'u':
            i += 2
            let lo = hex4()
            if lo < 0xDC00 or lo > 0xDFFF: bad("a \\u surrogate pair is not complete")
            cp = 0x10000 + ((cp - 0xD800) shl 10) + (lo - 0xDC00)
          if cp >= 0xD800 and cp <= 0xDFFF: bad("a \\u escape is half of a surrogate pair")
          result.add $Rune(cp)
        else: bad("\\" & $e & " is not an escape in a JSON string")
      elif ord(c) < 0x20: bad("a control character in a string")
      else:
        result.add c
        inc i
  proc value(): Value =
    ws()
    if i >= text.len: bad("a value is missing")
    let c = text[i]
    case c
    of '[':
      inc i
      var items: seq[Value]
      ws()
      if i < text.len and text[i] == ']':
        inc i
        return newList(items)
      while true:
        items.add value()
        ws()
        if i < text.len and text[i] == ',':
          inc i
        elif i < text.len and text[i] == ']':
          inc i
          return newList(items)
        else: bad("a , or ] is missing in an array")
    of '{':
      inc i
      var members: seq[Value]
      ws()
      if i < text.len and text[i] == '}':
        inc i
        return newList(members)
      while true:
        ws()
        if i >= text.len or text[i] != '"': bad("an object's member starts with its key, a string")
        let key = str()
        ws()
        if i >= text.len or text[i] != ':': bad("a : is missing after an object's key")
        inc i
        let v = value()
        let vl = newList(@[v])
        members.add newList(@[newList(@[newStr(key)]), vl])
        ws()
        if i < text.len and text[i] == ',':
          inc i
        elif i < text.len and text[i] == '}':
          inc i
          return newList(members)
        else: bad("a , or } is missing in an object")
    of '"': return newStr(str())
    of 't':
      if lit("true"): return newBool(true) else: bad("not a JSON value")
    of 'f':
      if lit("false"): return newBool(false) else: bad("not a JSON value")
    of 'n':
      if lit("null"): return newNone() else: bad("not a JSON value")
    of '-', '0'..'9':
      let start = i
      if text[i] == '-': inc i
      if i >= text.len or text[i] notin {'0'..'9'}: bad("not a JSON number")
      if text[i] == '0': inc i
      else:
        while i < text.len and text[i] in {'0'..'9'}: inc i
      var isFloat = false
      if i < text.len and text[i] == '.':
        isFloat = true
        inc i
        if i >= text.len or text[i] notin {'0'..'9'}: bad("a number's point needs digits after it")
        while i < text.len and text[i] in {'0'..'9'}: inc i
      if i < text.len and text[i] in {'e', 'E'}:
        isFloat = true
        inc i
        if i < text.len and text[i] in {'+', '-'}: inc i
        if i >= text.len or text[i] notin {'0'..'9'}: bad("an exponent needs digits")
        while i < text.len and text[i] in {'0'..'9'}: inc i
      let lit = text[start ..< i]
      if isFloat:
        let f = parseFloat(lit)
        if abs(f) == Inf: bad(lit & " is too large for an f64")
        return newFloat(f)
      else:
        let v = textNumber(if lit == "-0": "0" else: lit)
        if v.isNil: bad("not a JSON number")
        return v
    else: bad("not a JSON value")
  result = value()
  ws()
  if i < text.len: bad("more follows the value")

proc readJsonFile(filename: string): Value =
  let content = readFileText(filename, "JSON ")
  return parseJsonExact(content, filename)

proc readTable(op, filename: string): Value =
  let (sep, what) = case op
                    of "read_csv": (',', "CSV")
                    of "read_vcf": ('\t', "VCF")
                    else: ('\t', "TSV")
  let content = readFileText(filename, what & " ")
  var lines = content.split('\n')
  if lines.len > 0 and lines[^1].len == 0: lines.setLen(lines.len - 1)
  var rows: seq[seq[string]]
  var lineOf: seq[int]
  var header = false
  for k, line in lines:
    var l = if line.len > 0 and line[^1] == '\r': line[0 ..< ^1] else: line
    if op == "read_vcf":
      if l.startsWith("##"): continue
      if not header and l.startsWith("#"):
        l = l[1 .. ^1]
        header = true
    rows.add l.split(sep)
    lineOf.add k + 1
  if rows.len == 0: return newList(@[])
  let n = rows[0].len
  for k, r in rows:
    if r.len != n:
      let where = if op == "read_vcf": " (line " & $lineOf[k] & ")" else: ""
      fail(what & " file '" & filename & "': row " & $(k + 1) & where & " has " & $r.len &
           (if r.len == 1: " cell" else: " cells") & " and row 1 has " & $n &
           ": every row of a table has one cell for each column (a " &
           (if sep == ',': "comma" else: "tab") & " separates two cells, and nothing in a cell " &
           "is special: a quote is a character of its text).")
  var columns = newSeq[seq[Value]](n)
  for r in rows:
    for j, cell in r:
      let v = if cell.len == 0: nil else: textValue(cell)
      columns[j].add(if v != nil: v else: newStr(cell))
  columnsValue(columns)

proc readData(rt: Runtime; st: Stmt) =
  let filename = st.dataFile
  let v = case st.dataOp
          of "read_txt": newStr(readFileText(filename, ""))
          of "read_json": readJsonFile(filename)
          else:
            readTable(st.dataOp, filename)
  for nm in fileNames(st.dataOp, filename): rt.globals.define(nm, v)

proc valueJson(v: Value): JsonNode =
  if v.isNil: return newJNull()
  case v.kind
  of vkNone: newJNull()
  of vkBool: newJBool(v.b)
  of vkInt:
    if v.isBig:
      parseJson($v.big)
    else: newJInt(v.i)
  of vkFloat:
    if (v.f != v.f or abs(v.f) == Inf):
      fail("write.json cannot write " & $v & ": JSON has no infinity.")
    newJFloat(v.f)
  of vkStr: newJString(v.s)
  of vkToken: newJString(v.tok)
  of vkList:
    var arr = newJArray()
    for it in v.items: arr.add valueJson(it)
    arr
  of vkDist:
    fail("write.json writes numbers, texts, truth values, none and lists of them, and a distribution is none of these.")
  of vkGraph, vkNumSet, vkType:
    fail("write.json writes numbers, texts, truth values, none and lists of them, and " &
         kindText(v) & " is none of these.")

proc writeJson(rt: Runtime; st: Stmt) =
  let v = rt.globals.lookup(st.dataName)
  if v.isNil:
    fail("write.json: " & st.dataName & " is not defined.")
  let text = $valueJson(v)
  try:
    writeFile(inProgramDir(st.dataFile), text)
  except IOError as e:
    fail("Failed to write file '" & st.dataFile & "': " & asWritten(e.msg, st.dataFile))

proc writtenValue(rt: Runtime; st: Stmt; what: string): Value =
  result = rt.globals.lookup(st.dataName)
  if result.isNil:
    fail(what & ": " & st.dataName & " is not defined.")

proc cellText(v: Value; what, name: string; sep: char): string =
  case v.kind
  of vkStr:
    if sep in v.s or '\n' in v.s or '\r' in v.s:
      let sepName = if sep == ',': "a comma" else: "a tab"
      fail(what & ": the text " & $v & ", a cell of " & name & ", holds " &
           (if sep in v.s: sepName else: "a line break") & ", which a cell cannot hold (" & sepName &
           " separates cells and a line break rows; nothing in the file is special, so there is " &
           "no way to quote it).")
    v.s
  of vkInt: $v
  of vkFloat: plainFloat(v.f)
  of vkBool: (if v.b: "true" else: "false")
  of vkNone: "none"
  of vkToken: v.tok
  else:
    fail(what & ": a cell of " & name & " is " & $v & ", which is not a single value: a table is a " &
         "list of columns, each a list of single values (numbers, texts).")

proc writeTable(rt: Runtime; st: Stmt) =
  let what = st.dataOp.replace("_", ".")
  let sep = if st.dataOp == "write_csv": ',' else: '\t'
  let v = rt.writtenValue(st, what)
  if not v.isList:
    fail(what & ": " & st.dataName & " is " & $v & ", not a table: a table is a list of columns, " &
         "each a list (one column is \\lbrace (1, 2, 3) \\rbrace).")
  var n = -1
  for k, col in v.items:
    if not col.isList:
      fail(what & ": column " & $(k + 1) & " of " & st.dataName & " is " & $col & ", not a list: a " &
           "table is a list of columns, each a list (one column is \\lbrace (1, 2, 3) \\rbrace).")
    if n < 0: n = col.items.len
    elif col.items.len != n:
      fail(what & ": the columns of " & st.dataName & " differ in length (column 1 has " & $n &
           ", column " & $(k + 1) & " " & $col.items.len & "): every row has one cell for each " &
           "column, and nothing is padded.")
  var text = ""
  for r in 0 ..< max(n, 0):
    var cells: seq[string]
    for col in v.items: cells.add cellText(col.items[r], what, st.dataName, sep)
    text.add cells.join($sep) & "\n"
  try: writeFile(inProgramDir(st.dataFile), text)
  except IOError as e: fail("Failed to write file '" & st.dataFile & "': " & asWritten(e.msg, st.dataFile))

proc writeData(rt: Runtime; st: Stmt) =
  if st.dataOp == "write_json":
    rt.writeJson(st)
    return
  case st.dataOp
  of "write_txt":
    let v = rt.writtenValue(st, "write.txt")
    try: writeFile(inProgramDir(st.dataFile), display(v))
    except IOError as e: fail("Failed to write file '" & st.dataFile & "': " & asWritten(e.msg, st.dataFile))
  else: rt.writeTable(st)

proc staticChecks*(prog: Program): RunResult =
  result.syntaxErrors = checkSyntax(prog)
  if result.syntaxErrors.len > 0: return
  result.nameErrors = checkNames(prog)
  result.typeErrors = checkTypes(prog)
  var describes: seq[JsonNode]
  for st in prog.stmts & prog.unused:
    if st.kind == sDescribe: describes.add st.describe
  result.descErrors = precedenceErrors(describes) & evaluatorErrors(describes)

proc checkLines*(res: RunResult): seq[string] =
  if res.syntaxErrors.len > 0:
    for e in res.syntaxErrors: result.add "Syntax error: " & e
    return
  for e in res.nameErrors: result.add "Name error: " & e
  for e in res.typeErrors: result.add "Type error: " & e
  for e in res.descErrors: result.add "Description error: " & e

proc unusedWarnings*(prog: Program): seq[string] =
  proc warn(nm: string): string =
    "Warning: " & nm & " is defined but never used (no output, file write or description reaches it)."
  var reached = initHashSet[int]()
  var todo: seq[int]
  for i, st in prog.stmts:
    if st.kind == sOutput or st.kind == sData and st.dataOp.startsWith("write_") or
       st.kind == sDescribe and not st.describe{"evaluator"}.getBool: todo.add i
  while todo.len > 0:
    let i = todo.pop()
    if reached.containsOrIncl(i): continue
    todo.add prog.graph[i]
  for i, st in prog.stmts:
    if st.kind == sDescribe and st.describe{"evaluator"}.getBool and i notin reached:
      result.add warn(st.describe{"name"}.getStr)
  for st in prog.unused:
    let nm = case st.kind
             of sVar: st.name
             of sFunc: st.fnName
             of sSystem: st.sysName
             else: ""
    if nm.len > 0: result.add warn(nm)

type
  Sched = object
    lock: Lock
    n: int
    at, pos: seq[int]
    waitsLeft: seq[int]
    users: seq[seq[int]]
    state: seq[int]
    alone: seq[bool]
    running, aloneRunning: int
    prefixDone: int
    failPos: int
    failKind: int
    failMsg: string
    failExc: ref Exception
    finished: bool
    runOne: proc (i: int) {.closure.}

proc pump(s: ptr Sched): seq[int] =
  if s.aloneRunning > 0: return
  var firstAlone = s.n
  for p in s.prefixDone ..< s.n:
    let i = s.at[p]
    if s.alone[i] and s.state[i] != 2:
      firstAlone = p
      break
  let limit = min(firstAlone, s.failPos)
  for p in s.prefixDone ..< limit:
    let i = s.at[p]
    if s.state[i] == 0 and s.waitsLeft[i] == 0:
      s.state[i] = 1
      inc s.running
      result.add i
  if firstAlone < s.failPos and firstAlone == s.prefixDone and s.running == 0:
    let i = s.at[firstAlone]
    if s.state[i] == 0:
      s.state[i] = 1
      inc s.running
      inc s.aloneRunning
      result.add i

proc stmtTask(ctx: pointer; i: int) {.nimcall, gcsafe.}

proc settle(s: ptr Sched) =
  if s.running == 0 and s.prefixDone >= min(s.failPos, s.n): s.finished = true

proc complete(s: ptr Sched; i: int; kind: int; msg: string; exc: ref Exception) =
  var start: seq[int]
  acquire(s.lock)
  s.state[i] = if kind == 0: 2 else: 3
  dec s.running
  if s.alone[i]: dec s.aloneRunning
  if kind != 0:
    if s.pos[i] < s.failPos:
      s.failPos = s.pos[i]
      s.failKind = kind
      s.failMsg = msg
      s.failExc = exc
  else:
    for u in s.users[i]: dec s.waitsLeft[u]
  while s.prefixDone < s.n and s.state[s.at[s.prefixDone]] == 2: inc s.prefixDone
  start = pump(s)
  settle(s)
  release(s.lock)
  for j in start: submitTask(stmtTask, cast[pointer](s), j)
  notifyAll()

proc stmtTask(ctx: pointer; i: int) =
  let s = cast[ptr Sched](ctx)
  {.cast(gcsafe).}:
    try:
      s.runOne(i)
      complete(s, i, 0, "", nil)
    except RtError as e:
      complete(s, i, 1, e.msg, nil)
    except CannotWorkOut as e:
      complete(s, i, 4, e.msg, nil)
    except Unsupported as e:
      complete(s, i, 2, e.msg, nil)
    except CatchableError, Defect:
      complete(s, i, 3, "", getCurrentException())

proc runScheduled(prog: Program; order: seq[int]; plan: StmtPlan; runOne: proc (i: int) {.closure.}) =
  var s = Sched(n: prog.stmts.len, runOne: runOne, alone: plan.alone)
  initLock(s.lock)
  s.at = order
  s.pos = newSeq[int](s.n)
  for p, i in order: s.pos[i] = p
  s.waitsLeft = newSeq[int](s.n)
  s.users = newSeq[seq[int]](s.n)
  s.state = newSeq[int](s.n)
  s.failPos = s.n
  for i in 0 ..< s.n:
    for j in plan.waits[i]:
      inc s.waitsLeft[i]
      s.users[j].add i
  let sp = addr s
  acquire(s.lock)
  let start = pump(sp)
  settle(sp)
  release(s.lock)
  for j in start: submitTask(stmtTask, cast[pointer](sp), j)
  helpUntil(proc (): bool =
    acquire(sp.lock)
    result = sp.finished
    release(sp.lock))
  deinitLock(s.lock)
  if s.failPos < s.n:
    case s.failKind
    of 1: raise newException(RtError, s.failMsg)
    of 2: raise newException(Unsupported, s.failMsg)
    of 4: raise newException(CannotWorkOut, s.failMsg)
    else: raise s.failExc

type
  OutCtx = object
    rt: Runtime
    one: proc (r: Runtime; k: int) {.closure.}
    failed: ptr UncheckedArray[bool]

proc outputBody(ctx: pointer; k: int) {.nimcall, gcsafe.} =
  let t = cast[ptr OutCtx](ctx)
  {.cast(gcsafe).}:
    try:
      t.one(t.rt.forTask(), k)
    except CatchableError, Defect:
      t.failed[k] = true

proc parallelOutputs(rt: Runtime; exprs: seq[Node]; one: proc (r: Runtime; k: int) {.closure.}) =
  var failed = newSeq[bool](exprs.len)
  var ctx = OutCtx(rt: rt, one: one, failed: cast[ptr UncheckedArray[bool]](addr failed[0]))
  if reportParallel:
    stderr.writeLine "PARALLEL: " & $exprs.len & " outputs on " & $threadBudget & " threads"
  parallelFor(exprs.len, outputBody, addr ctx)
  for k in 0 ..< exprs.len:
    if failed[k]: one(rt, k)

proc run*(prog: Program; order: seq[int]; plan = StmtPlan()): RunResult =
  let rt = Runtime(globals: newScope(), traits: newTraitEnv(),
                   funcs: newTable[string, FuncDef](),
                   defBodies: newTable[string, Node](),
                   systems: newTable[string, SysDef](),
                   describedAs: newTable[string, seq[JsonNode]](),
                   evaluators: newTable[string, bool]())
  rt.traits.descs = rt.describedAs
  rt.globals.isGlobal = true
  for st in prog.stmts:
    case st.kind
    of sVar:
      if st.name notin rt.globals.vars: rt.globals.vars[st.name] = nil
    of sFunc:
      if st.fnName notin rt.funcs: rt.funcs[st.fnName] = FuncDef()
    of sTokens:
      for nm in st.tokenNames:
        if nm notin rt.globals.vars: rt.globals.vars[nm] = nil
    of sDescribe:
      let nm = st.describe{"name"}.getStr
      if nm.len > 0 and nm notin rt.globals.vars: rt.globals.vars[nm] = nil
    of sData:
      if st.dataOp.startsWith("read_"):
        for nm in fileNames(st.dataOp, st.dataFile):
          if nm notin rt.globals.vars: rt.globals.vars[nm] = nil
    else: discard
  resetRng(if prog.seeds.len > 0: prog.seeds[^1] else: 1'u64)
  if traceOn: traceGlobals = rt.globals
  for st in prog.stmts:
    case st.kind
    of sTokens:
      for nm in st.tokenNames: rt.traits.tokenNames.incl nm
    of sDescribe:
      for nm in ownTokens(st.describe): rt.traits.tokenNames.incl nm
      for p in st.describe{"params"}.getElems: rt.traits.tokenNames.incl p.getStr
    else: discard
  for st in prog.stmts:
    if st.kind == sVar and not st.isTemplate and st.body != nil:
      rt.defBodies[st.name] = st.body
  var firstOut = newSeq[int](prog.stmts.len)
  var nOut = 0
  for i, st in prog.stmts:
    firstOut[i] = nOut
    if st.kind == sOutput: nOut += st.exprs.len
  var outputs = newSeq[string](nOut)
  var kinds = newSeq[string](nOut)
  template guarded(body: untyped) =
    try:
      body
    except RtError as e:
      result.outputs = @[]
      result.error = e.msg
      return
  proc define(rt: Runtime; st: Stmt) =
    if st.isTemplate:
      let tv = rt.templateValue(st.body, rt.globals)
      tv.templateName = st.name
      rt.globals.define(st.name, tv)
      return
    rt.inDefinition = true
    let v = rt.withStmt(st.body, rt.globals, proc (): Value = rt.eval(st.body, rt.globals))
    rt.inDefinition = false
    rt.globals.define(st.name, typed(v, st.varType, st.name))
  proc output(rt: Runtime; e: Node; kind: var string): string =
    rt.inDefinition = false
    try:
      let v = rt.withStmt(e, rt.globals, proc (): Value = rt.eval(e, rt.globals))
      kind = $v.kind
      display(v)
    except OutputError as oe:
      kind = "error"
      "Error: " & oe.msg
  proc runOutput(rt: Runtime; e: Node; k: int; i = -1) =
    if traceOn: traceUnit = "s" & $i & " output " & $(k + 1)
    outputs[k] = rt.output(e, kinds[k])
  proc runStmt(rt: Runtime; st: Stmt; i: int) =
    case st.kind
    of sData:
      if st.dataOp.startsWith("read_"):
        if traceOn: traceUnit = "s" & $i & " data " & st.dataFile
        rt.readData(st)
      else:
        if traceOn: traceUnit = "s" & $i & " write " & st.dataName
        rt.writeData(st)
    of sDescribe:
      if traceOn: traceUnit = "s" & $i & " describe " & st.describe{"name"}.getStr
      rt.describe(st.describe)
    of sTokens:
      if traceOn: traceUnit = "s" & $i & " tokens"
      for nm in st.tokenNames: rt.globals.define(nm, newToken(nm))
    of sVar:
      if traceOn: traceUnit = "s" & $i & " def " & st.name
      rt.define(st)
      if traceOn: traceRead("end", st.name)
    of sFunc:
      var f = rt.funcs.getOrDefault(st.fnName, nil)
      if f.isNil:
        f = FuncDef()
        rt.funcs[st.fnName] = f
      f.params = st.params
      f.paramTypes = st.paramTypes
      f.body = st.fnBody
      f.returnType = st.returnType
      f.registered.store(true, moRelease)
    of sSystem:
      if traceOn: traceUnit = "s" & $i & " system " & st.sysName
      rt.processSystemDef(st)
    of sOutput:
      if i < plan.outputs.len and plan.outputs[i] and threadBudget > 1 and
         not traceOn:
        rt.parallelOutputs(st.exprs, proc (r: Runtime; k: int) = r.runOutput(st.exprs[k], firstOut[i] + k, i))
      else:
        for k, e in st.exprs: rt.runOutput(e, firstOut[i] + k, i)
  if plan.waits.len == prog.stmts.len and threadBudget > 1 and not traceOn:
    guarded:
      runScheduled(prog, order, plan, proc (i: int) = rt.forTask().runStmt(prog.stmts[i], i))
  else:
    guarded:
      for i in order: rt.runStmt(prog.stmts[i], i)
  result.outputs = outputs
  result.kinds = kinds
  return
