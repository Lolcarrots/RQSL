import fmath

type Rng* = object
  state*: array[4, uint64]

proc rotl(x: uint64; k: int): uint64 {.inline.} = (x shl k) or (x shr (64 - k))

proc splitmix64(state: var uint64): uint64 =
  state += 0x9e3779b97f4a7c15'u64
  var z = state
  z = (z xor (z shr 30)) * 0xbf58476d1ce4e5b9'u64
  z = (z xor (z shr 27)) * 0x94d049bb133111eb'u64
  z xor (z shr 31)

proc initRng*(seed: uint64): Rng =
  var s = seed
  for k in 0 .. 3: result.state[k] = splitmix64(s)

proc next*(r: var Rng): uint64 =
  result = rotl(r.state[1] * 5, 7) * 9
  let t = r.state[1] shl 17
  r.state[2] = r.state[2] xor r.state[0]
  r.state[3] = r.state[3] xor r.state[1]
  r.state[1] = r.state[1] xor r.state[2]
  r.state[0] = r.state[0] xor r.state[3]
  r.state[2] = r.state[2] xor t
  r.state[3] = rotl(r.state[3], 45)

proc nextFloat*(r: var Rng): float64 =
  float64(r.next() shr 11) * (1.0 / 9007199254740992.0)

proc nextGaussian*(r: var Rng): float64 =
  var u1 = r.nextFloat()
  while u1 == 0.0: u1 = r.nextFloat()
  let u2 = r.nextFloat()
  fsqrt(-2.0 * fln(u1)) * fcos(2.0 * 3.141592653589793 * u2)

var progRng* = initRng(1'u64)
var progSeed* = 1'u64

proc resetRng*(seed: uint64) =
  progSeed = seed
  progRng = initRng(seed)
