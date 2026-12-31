#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
out=${1:-bin/rqsl}
src=${SRC:-src/rqsl.nim}
mkdir -p "$(dirname "$out")"
if grep -rnE '\b(float32|cfloat|Float32)\b' src; then
  echo "build.sh: float32 is not allowed in the runtime" >&2
  exit 1
fi
FP='-ffp-contract=off -fno-fast-math -fexcess-precision=standard -msse2 -mfpmath=sse -fno-associative-math -fno-reciprocal-math -fsigned-zeros -ftrapping-math -fmath-errno -fno-finite-math-only -fno-unsafe-math-optimizations -fno-tree-vectorize -fno-tree-slp-vectorize'
nimver=$(nim -v 2>/dev/null | head -1 | sed -n 's/.*Version \([0-9.]*\).*/\1/p')
if [ "$nimver" != "2.2.4" ]; then
  echo "build.sh: note: Nim ${nimver:-(version unknown)}, not 2.2.4, the version the runtime is checked with: its library may compile to other machine code" >&2
fi
cache=$(mktemp -d)
nim c --hints:off --warnings:off -d:release --threads:on --mm:atomicArc \
    --gcc.options.speed:"-O3 -fno-strict-aliasing -fno-ident" --nimcache:"$cache" \
    -d:threadBudget=${THREADS:-1} --path:src --passC:"$FP" -o:"$out" "$src"
cat "$cache"/*.json | awk -v fp="$FP" '
BEGIN {
  nfp = split(fp, need, " ")
  nbad = split("-ffast-math -Ofast -funsafe-math-optimizations -fassociative-math -freciprocal-math -ffinite-math-only -fno-math-errno -fno-signed-zeros -fno-trapping-math -ffp-contract=fast -mfma -march -mtune=native -mavx -ftree-vectorize -ftree-slp-vectorize -mfpmath=387", bad, " ")
}
/"compile": \[/ { inside = 1; depth = 0; next }
inside && /^ *\[ *$/ { depth++; k = 0; next }
inside && /^ *\],? *$/ { if (depth == 0) inside = 0; else depth--; next }
inside && depth == 1 && /^ *"/ {
  k++
  if (k != 2) next
  line = $0; sub(/^ *"/, "", line); sub(/",? *$/, "", line)
  n++
  delete have; nw = split(line, w, " ")
  for (i = 1; i <= nw; i++) have[w[i]] = 1
  missing = ""; found = ""
  for (i = 1; i <= nfp; i++) if (!(need[i] in have)) missing = missing " " need[i]
  for (i = 1; i <= nw; i++) for (j = 1; j <= nbad; j++) {
    b = bad[j]
    if (w[i] == b || index(w[i], b "=") == 1 || ((b == "-march" || b == "-mavx") && index(w[i], b) == 1)) { found = found " " w[i]; break }
  }
  if (missing != "" || found != "") {
    why = (missing == "" ? "" : "missing" missing) (missing != "" && found != "" ? ";" : "") (found == "" ? "" : " not allowed" found)
    sub(/^ /, "", why)
    print "build.sh: a C compile command breaks the precision flags: " why > "/dev/stderr"
    bad_seen = 1; exit 1
  }
}
END {
  if (bad_seen) exit 1
  if (n == 0) { print "build.sh: no compile commands to check" > "/dev/stderr"; exit 1 }
}'
rm -rf "$cache"
objdump -d --no-show-raw-insn "$out" | awk '
BEGIN {
  n = split("addsd subsd mulsd divsd sqrtsd minsd maxsd ucomisd comisd cvtsi2sd cvtsi2sdq cvtsi2sdl cvttsd2si cvttsd2siq cvtsd2si cvtsd2siq andpd andnpd orpd xorpd movmskpd unpcklpd unpckhpd shufpd movsd movapd movupd movhpd movlpd movaps movups movhps movlps movhlps movlhps xorps andps andnps orps fnstcw fldcw", a, " ")
  for (i = 1; i <= n; i++) allowed[a[i]] = 1
  nlib = split("system std pure posix core impure deprecated packages windows", lib, " ")
}
function own(fn,    i, rest, p, mod, j) {
  i = index(fn, "__")
  if (i == 0) return 0
  rest = substr(fn, i + 2); sub(/\..*/, "", rest)
  for (p = length(rest) - 2; p > 1; p--) if (substr(rest, p) ~ /^_u[0-9]/) break
  if (p <= 1) return 0
  mod = substr(rest, 1, p - 1); sub(/^_+/, "", mod)
  for (j = 1; j <= nlib; j++) if (mod == lib[j] || index(mod, lib[j] "Z") == 1) return 0
  return 1
}
/^[0-9a-f]+ <.+>:$/ { fn = $0; sub(/^[0-9a-f]+ </, "", fn); sub(/>:$/, "", fn); next }
{
  if (split($0, parts, "\t") < 2) next
  m = parts[2]; sub(/^[ ]+/, "", m); sub(/[ ].*/, "", m)
  if (m in allowed) next
  if (m ~ /^cmp/ && m ~ /sd$/) next
  if ((m ~ /^[fv]/ || m ~ /(ss|ps|sd|pd|ph)$/ || m ~ /cvt/ || m ~ /^rcp/ || m ~ /^rsqrt/) && m != "fs")
    print (own(fn) ? "bad" : "other") "\t" fn "\t" m
}' | LC_ALL=C sort | uniq -c | awk '
{
  split($0, f, "\t"); split(f[1], h, " ")
  kind = h[2]; item = f[3] " (" h[1] ")"
  if (f[2] == last[kind]) text[kind] = text[kind] ", " item
  else text[kind] = (text[kind] == "" ? "" : text[kind] "; ") f[2] ": " item
  last[kind] = f[2]
}
END {
  if (text["other"] != "")
    print "build.sh: note: floating-point instructions outside binary64 SSE2 in code that is not the runtime'"'"'s own (Nim'"'"'s library or the C toolchain; whether the runtime'"'"'s numbers pass through it depends on the function): " text["other"] > "/dev/stderr"
  if (text["bad"] != "") {
    print "build.sh: the runtime'"'"'s own code has floating-point instructions outside binary64 SSE2: " text["bad"] > "/dev/stderr"
    exit 1
  }
}'
