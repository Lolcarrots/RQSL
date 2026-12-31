import std/[json, os, osproc, strutils, posix, times, streams]
import ../rt/[ir, fromjson, program, compiled]
import codegen, fpcheck, effects

proc frontEnd*(): string =
  getAppDir().parentDir.parentDir / "prolog" / "pj.sh"

proc runtimeSrc*(): string =
  getAppDir().parentDir / "src"

proc readProgram*(file, errFile: string; text: var string): int =
  if not file.endsWith(".rqsl"):
    echo "rqsl: " & file & " is not a program: a program's file name ends in .rqsl"
    return 2
  let fe = frontEnd()
  if not fileExists(fe):
    echo "rqsl: the parser is not at " & fe
    return 2
  if not fileExists(file):
    echo "Error reading file: cannot open " & file
    return 1
  let (o, code) = execCmdEx(quoteShellCommand([fe, file]) & " 2> " & quoteShell(errFile),
                            options = {poUsePath, poEvalCommand})
  let err = try: readFile(errFile) except IOError: ""
  if err.len > 0: stderr.write err
  if code != 0:
    try:
      let fj = parseJson(o)
      if fj.kind == JObject and fj.hasKey("error"):
        let e = fj["error"]
        echo "Syntax error: " & (if e.kind == JString: e.getStr else: $e)
        return 1
    except JsonParsingError, ValueError:
      discard
    echo "rqsl: the parser failed on " & file
    return 2
  text = o
  0

proc emit*(text, dir, name: string; warnings: bool; showPlan = false): int =
  var js: JsonNode
  try:
    js = parseJson(text)
  except JsonParsingError as e:
    echo "Error parsing JSON: " & e.msg
    return 1
  if js.kind == JObject and js.hasKey("error"):
    let e = js["error"]
    echo "Syntax error: " & (if e.kind == JString: e.getStr else: $e)
    return 1
  let prog = toProgram(js)
  if prog.graphProblem.len > 0:
    echo "Syntax error: " & prog.graphProblem
    return 1
  if warnings:
    for w in unusedWarnings(prog): stderr.writeLine w
  let found = checkLines(staticChecks(prog))
  if found.len > 0:
    for e in found: echo e
    return 1
  let order = graphOrder(prog)
  let nodes = programNodes(prog)
  let pl = plan(prog, order, nodes)
  if showPlan:
    for p, i in order:
      let st = prog.stmts[i]
      let what = case st.kind
                 of sVar: "definition of " & st.name
                 of sFunc: "function " & st.fnName
                 of sOutput: "output"
                 else: $st.kind
      stderr.writeLine "plan: " & $p & ". statement " & $i & " (" & what & "): " & pl.why[i] &
        (if pl.waits[i].len > 0: ", waits for " & $pl.waits[i] else: "")
    stderr.writeLine "plan: " & $pl.terms.len & " iterating nodes whose terms are marked " &
      "available to a thread, " & $pl.operands.len & " nodes whose operands are"
  writeFile(dir / name & ".json", text)
  for (md, text) in generate(nodes, order, pl, name & ".json", name, shapeHash(nodes)):
    writeFile(dir / md & ".nim", text)
  0

proc threads*(): string = getEnv("THREADS", "1")

const checkedNim* = "2.2.4"

proc nimPath(): string = findExe("nim")

var nimVer = ""
proc nimVersion(): string =
  if nimVer.len == 0:
    let nim = nimPath()
    if nim.len > 0 and fileExists(nim):
      let (o, code) = execCmdEx(quoteShell(nim) & " -v")
      if code == 0:
        let ws = o.splitLines()[0].splitWhitespace
        let i = ws.find("Version")
        if i >= 0 and i + 1 < ws.len: nimVer = ws[i + 1]
  nimVer

proc nimcacheName(): string =
  "nimcache_t" & threads() & (if nimVersion().len > 0: "_nim" & nimVersion() else: "")

proc cacheDir*(): string =
  result = getHomeDir() / ".cache" / "rqsl"
  createDir(result / nimcacheName())
  createDir(result / "work")

# runtime is compiled once for each thread budget (with lock) before checks are done
proc compileMain*(mainText, outFile: string): string =
  let cache = cacheDir()
  let nimcache = cache / nimcacheName()
  let build = cache / "build"
  createDir(build)
  let lockFile = cache / "lock"
  let fd = posix.open(lockFile.cstring, O_CREAT or O_RDWR, 0o644)
  if fd < 0: return "cannot open " & lockFile
  defer: discard posix.close(fd)
  if lockf(fd, F_LOCK, 0) != 0: return "cannot lock " & lockFile
  let mainFile = build / "main.nim"
  let exe = build / "main"
  writeFile(mainFile, mainText)
  removeFile(exe)
  let fp = fpFlags.join(" ")
  var args = @["c", "--hints:off", "--warnings:off", "-d:release", "--threads:on", "--mm:atomicArc",
               "--gcc.options.speed:-O3 -fno-strict-aliasing -fno-ident",
               "--nimcache:" & nimcache, "-d:threadBudget=" & threads(),
               "--path:" & runtimeSrc(), "--path:" & cache / "work", "--passC:" & fp, "-o:" & exe]
  args.add mainFile
  let nim = nimPath()
  if nim.len == 0 or not fileExists(nim):
    return "the Nim compiler (nim, " & checkedNim & ") is not on the PATH: put it there"
  if nimVersion() != checkedNim:
    stderr.writeLine "rqsl: note: Nim " & (if nimVersion().len > 0: nimVersion() else: "(version unknown)") &
      ", not " & checkedNim & ", the version rqsl is tested with: its library may compile " &
      "to other machine code"
  let p = startProcess(nim, args = args, options = {poStdErrToStdOut})
  let outText = p.outputStream.readAll
  let code = p.waitForExit
  p.close
  if code != 0: return "nim c failed:\n" & outText
  let c = commandProblem(nimcache / "main.json")
  if c.len > 0: return c
  let i = instructionProblem(exe)
  if i.len > 0: return i
  moveFile(exe, outFile)
  ""

proc forget*(work: string) =
  let cache = cacheDir()
  let id = work.extractFilename
  for f in walkDir(cache / nimcacheName()):
    let nm = f.path.extractFilename
    if nm.startsWith("@m") and id in nm: removeFile(f.path)
  removeDir(work)

proc newWork*(): string =
  let id = "w" & $getCurrentProcessId() & "_" & $(epochTime() * 1e6).int64
  result = cacheDir() / "work" / id
  createDir(result)
