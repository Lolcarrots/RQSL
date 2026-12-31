import std/[json, os, osproc, strutils, sets, tables]

# float is 64 only, no fused multiply-add, no fast-math, no x87 ext precision, no vectorized reordering, and everything gets rounded to nearest
const fpFlags* = ["-ffp-contract=off", "-fno-fast-math", "-fexcess-precision=standard", "-msse2",
                  "-mfpmath=sse", "-fno-associative-math", "-fno-reciprocal-math", "-fsigned-zeros",
                  "-ftrapping-math", "-fmath-errno", "-fno-finite-math-only",
                  "-fno-unsafe-math-optimizations",
                  "-fno-tree-vectorize", "-fno-tree-slp-vectorize"]

const loosening = ["-ffast-math", "-Ofast", "-funsafe-math-optimizations", "-fassociative-math",
                   "-freciprocal-math", "-ffinite-math-only", "-fno-math-errno", "-fno-signed-zeros",
                   "-fno-trapping-math", "-ffp-contract=fast", "-mfma", "-march", "-mtune=native",
                   "-mavx", "-mfpmath=387", "-ftree-vectorize", "-ftree-slp-vectorize"]

proc commandProblem*(cacheJson: string): string =
  let j = try: parseFile(cacheJson)
          except CatchableError as e: return "cannot read " & cacheJson & ": " & e.msg
  var n = 0
  for c in j{"compile"}.getElems:
    if c.kind != JArray or c.len < 2: continue
    inc n
    let words = c[1].getStr.splitWhitespace
    let ws = words.toHashSet
    var missing: seq[string]
    for f in fpFlags:
      if f notin ws: missing.add f
    var found: seq[string]
    for w in words:
      for b in loosening:
        if w == b or w.startsWith(b & "=") or (b == "-march" and w.startsWith("-march")) or
           (b == "-mavx" and w.startsWith("-mavx")):
          found.add w
    if missing.len > 0 or found.len > 0:
      return "a C compile command breaks the precision flags: missing " & $missing &
        ", loosening " & $found
  if n == 0 and j{"link"}.getElems.len == 0: return "no C compile commands to check"
  ""

const allowed = ["addsd", "subsd", "mulsd", "divsd", "sqrtsd", "minsd", "maxsd", "ucomisd", "comisd",
                 "cvtsi2sd", "cvtsi2sdq", "cvtsi2sdl", "cvttsd2si", "cvttsd2siq", "cvtsd2si",
                 "cvtsd2siq", "andpd", "andnpd", "orpd", "xorpd", "movmskpd", "unpcklpd",
                 "unpckhpd", "shufpd", "movsd", "movapd", "movupd", "movhpd", "movlpd",
                 "movaps", "movups", "movhps", "movlps", "movhlps", "movlhps", "xorps", "andps",
                 "andnps", "orps", "fnstcw", "fldcw"]

const libMods = ["system", "std", "pure", "posix", "core", "impure", "deprecated", "packages",
                 "windows"]

proc ownCode*(fn: string): bool =
  let i = fn.find("__")
  if i < 0: return false
  var rest = fn[i + 2 .. ^1]
  let dot = rest.find('.')
  if dot >= 0: rest = rest[0 ..< dot]
  let j = rest.rfind("_u")
  if j <= 0 or j + 2 >= rest.len or rest[j + 2] notin {'0'..'9'}: return false
  var m = rest[0 ..< j]
  while m.len > 0 and m[0] == '_': m = m[1 .. ^1]
  for l in libMods:
    if m == l or m.startsWith(l & "Z"): return false
  true

proc instructionProblem*(binary: string): string =
  let (dis, code) = execCmdEx("objdump -d --no-show-raw-insn " & quoteShell(binary))
  if code != 0: return "objdump failed on " & binary
  let ok = allowed.toHashSet
  var bad = initOrderedTable[string, int]()
  var fn = ""
  for line in dis.splitLines:
    if line.endsWith(">:") and " <" in line:
      fn = line[line.find(" <") + 2 .. ^3]
      continue
    if not ownCode(fn): continue
    let parts = line.split('\t')
    if parts.len < 2: continue
    let ws = parts[1].splitWhitespace
    if ws.len == 0: continue
    let m = ws[0]
    if m in ok: continue
    if m.startsWith("cmp") and m.endsWith("sd"): continue
    let isFp = m.startsWith("f") or m.startsWith("v") or
               m.endsWith("ss") or m.endsWith("ps") or m.endsWith("sd") or m.endsWith("pd") or
               m.endsWith("ph") or "cvt" in m or m.startsWith("rcp") or m.startsWith("rsqrt")
    if isFp and m != "fs":
      let k = fn & ": " & m
      bad[k] = bad.getOrDefault(k, 0) + 1
  if bad.len == 0: return ""
  var ps: seq[string]
  for k, v in bad: ps.add k & " (" & $v & ")"
  "the program's or the runtime's own code has floating-point instructions outside binary64 " &
    "SSE2: " & ps.join(", ")
