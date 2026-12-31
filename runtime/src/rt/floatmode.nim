import std/[math, strutils]

proc toHexStr(x: uint32): string = toHex(x, 8)

var sink {.volatile.}: float64

proc mmGetcsr(): uint32 {.importc: "_mm_getcsr", header: "<xmmintrin.h>".}
proc mmSetcsr(x: uint32) {.importc: "_mm_setcsr", header: "<xmmintrin.h>".}

const
  csrMode* = 0x1F80'u32
  csrFlags = 0x3F'u32
  x87Mode* = 0x027F'u16
  x87Bits = 0x1F3F'u16

proc x87Get(): uint16 =
  var cw: uint16
  {.emit: "__asm__ volatile (\"fnstcw %0\" : \"=m\" (`cw`));".}
  cw

proc x87Set(cw: uint16) =
  var c = cw
  {.emit: "__asm__ volatile (\"fldcw %0\" : : \"m\" (`c`));".}

# rounding to nearest, no flush to zero, x87 53-bit. set at start of every program and thread
proc setFloatMode*() =
  mmSetcsr(csrMode)
  x87Set(x87Mode)

proc floatModeProblem*(): string =
  let csr = mmGetcsr() and not csrFlags
  if csr != csrMode:
    var parts: seq[string]
    if (csr and 0x8000'u32) != 0: parts.add "subnormal results flushed to zero (FTZ)"
    if (csr and 0x0040'u32) != 0: parts.add "subnormal inputs read as zero (DAZ)"
    if (csr and 0x6000'u32) != 0: parts.add "a rounding mode other than to nearest"
    if (csr and 0x1F80'u32) != 0x1F80'u32: parts.add "a floating-point exception unmasked"
    return "the SSE control register is 0x" & toHexStr(csr) & ": " & parts.join(", ")
  let cw = x87Get() and x87Bits
  if cw != (x87Mode and x87Bits):
    return "the x87 control word is 0x" & toHexStr(uint32(cw)) & ", not 53-bit precision rounding to nearest"
  ""

proc v(x: float64): float64 =
  sink = x
  sink

proc bitsOf(x: float64): uint64 = cast[uint64](x)

proc floatModeCheck*(): string =
  let mode = floatModeProblem()
  if mode.len > 0: return mode
  if bitsOf(v(0.1) + v(0.2)) != 0x3FD3333333333334'u64:
    return "0.1 + 0.2 is not the binary64 sum"
  if bitsOf(v(1.0) / v(3.0)) != 0x3FD5555555555555'u64:
    return "1 / 3 is not the correctly rounded quotient"
  if bitsOf(sqrt(v(2.0))) != 0x3FF6A09E667F3BCD'u64:
    return "sqrt(2) is not the correctly rounded root"
  let big = v(1e308) * v(10.0)
  if v(big) / v(10.0) != Inf:
    return "(1e308 * 10) / 10 is not inf: an intermediate kept more range than binary64"
  let a = v(1.0 + 7.450580596923828e-09)
  let b = v(1.0 - 7.450580596923828e-09)
  if a * b - v(1.0) != 0.0:
    return "(1 + 2^-27)(1 - 2^-27) - 1 is not 0: a product kept more precision than binary64"
  let tiny = v(2.2250738585072014e-308) / v(2.0)
  if tiny == 0.0 or bitsOf(v(5e-324)) != 1'u64:
    return "a subnormal number became 0"
  let nan = v(0.0) / v(0.0)
  if nan == nan:
    return "NaN compares equal to itself"
  if (v(1e16) + v(1.0)) - v(1e16) != 0.0:
    return "(1e16 + 1) - 1e16 is not 0: additions were regrouped"
  ""
