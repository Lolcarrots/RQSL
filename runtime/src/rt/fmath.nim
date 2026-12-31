import std/math
import rounded_math, rounded_special, values

template cr(crCall: untyped): untyped =
  try:
    crCall
  except CRUndecided as e:
    fail(e.msg & ".")

proc fsin*(x: float64): float64 = cr(crSin(x))
proc fcos*(x: float64): float64 = cr(crCos(x))
proc ftan*(x: float64): float64 = cr(crTan(x))
proc fasin*(x: float64): float64 = cr(crAsin(x))
proc facos*(x: float64): float64 = cr(crAcos(x))
proc fatan*(x: float64): float64 = cr(crAtan(x))
proc fatan2*(y, x: float64): float64 = cr(crAtan2(y, x))
proc fsinh*(x: float64): float64 = cr(crSinh(x))
proc fcosh*(x: float64): float64 = cr(crCosh(x))
proc ftanh*(x: float64): float64 = cr(crTanh(x))
proc fexp*(x: float64): float64 = cr(crExp(x))
proc fln*(x: float64): float64 = cr(crLn(x))
proc flog10*(x: float64): float64 = cr(crLog10(x))
proc flog2*(x: float64): float64 = cr(crLog2(x))
proc flogBase*(x, base: float64): float64 = cr(crLogBase(x, base))
proc fpow*(x, y: float64): float64 = cr(crPow(x, y))
proc fsqrt*(x: float64): float64 = sqrt(x)
proc ferf*(x: float64): float64 = cr(crErf(x))
proc fgamma*(x: float64): float64 = cr(crGamma(x))
proc ffloor*(x: float64): float64 = crFloor(x)
proc fceil*(x: float64): float64 = crCeil(x)
proc fround*(x: float64): float64 = crRound(x)
