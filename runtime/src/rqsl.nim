import std/[os, osproc]
import compiler/driver

const usage = "Usage: rqsl PROGRAM.rqsl [-o OUT] [--no-warnings] [--plan] [--keep]"

proc main() =
  var file, outFile = ""
  var warnings = true
  var showPlan = false
  var keep = false
  var k = 1
  while k <= paramCount():
    let a = paramStr(k)
    case a
    of "-o":
      if k == paramCount():
        echo "rqsl: -o needs the executable's name"
        quit(2)
      inc k
      outFile = paramStr(k)
    of "--no-warnings": warnings = false
    of "--plan": showPlan = true
    of "--keep": keep = true
    else:
      if a.len > 0 and a[0] == '-' or file.len > 0:
        echo "rqsl: " & a & " is not something rqsl takes"
        echo usage
        quit(2)
      file = a
    inc k
  if file.len == 0:
    echo usage
    echo "  (without -o the program is compiled, then run)"
    quit(0)
  let andRun = outFile.len == 0
  if andRun: outFile = file.changeFileExt("")
  let work = newWork()
  let id = work.extractFilename
  let md = "p_" & id
  var text: string
  var r = readProgram(file, work / md & ".front_err", text)
  if r == 0: r = emit(text, work, md, warnings, showPlan)
  if r != 0:
    removeDir(work)
    quit(r)
  let problem = compileMain("import \"" & id & "/" & md & "\"\nrun_" & md & "()\n",
                            absolutePath(outFile))
  if keep: stderr.writeLine "rqsl: the generated code is in " & work
  else: forget(work)
  if problem.len > 0:
    stderr.writeLine "rqsl: " & problem
    quit(2)
  if andRun:
    let p = startProcess(absolutePath(outFile), options = {poParentStreams})
    let code = p.waitForExit()
    p.close()
    quit(code)

main()
