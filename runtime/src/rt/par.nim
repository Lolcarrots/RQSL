import std/[locks, atomics, posix]
import floatmode

const threadBudget* {.intdefine.} = 1

type
  Body* = proc (ctx: pointer; i: int) {.nimcall, gcsafe.}
  Job = object
    body: Body
    ctx: pointer
    n: int
    base: int
    next: Atomic[int]
    finished: int
    users: int
    task: bool
  Pool = object
    lock: Lock
    wake: Cond
    done: Cond
    jobs: seq[ptr Job]
    quit: bool

var pool: Pool
var poolStarted = false
var poolLockReady = false
var workers: array[max(threadBudget - 1, 1), Pthread]
const workerStack = 64 * 1024 * 1024
var modeBroken*: Atomic[bool]
var workerId* {.threadvar.}: int

proc ensureLock() =
  if not poolLockReady:
    initLock(pool.lock)
    initCond(pool.wake)
    initCond(pool.done)
    poolLockReady = true

proc takeable(j: ptr Job): bool {.inline.} = j.next.load(moRelaxed) < j.n

proc runPieces(job: ptr Job): int =
  while true:
    let i = job.next.fetchAdd(1)
    if i >= job.n: break
    job.body(job.ctx, job.base + i)
    inc result

proc finish(job: ptr Job; count: int) =
  job.finished += count
  dec job.users
  if job.task and job.finished >= job.n and job.users == 0:
    deallocShared(job)
  broadcast(pool.done)

proc pick(): ptr Job =
  for j in pool.jobs:
    if j.takeable: return j
  nil

proc prune() =
  var k = 0
  for j in pool.jobs:
    if j.takeable:
      pool.jobs[k] = j
      inc k
  pool.jobs.setLen(k)

proc workOnce(): bool =
  let j = pick()
  if j.isNil: return false
  inc j.users
  release(pool.lock)
  let c = runPieces(j)
  if workerId != 0 and floatModeProblem().len > 0: modeBroken.store(true)
  acquire(pool.lock)
  prune()
  finish(j, c)
  true

proc workerLoop(id: int) =
  workerId = id
  setFloatMode()
  {.cast(gcsafe).}:
    acquire(pool.lock)
    while true:
      if pool.quit: break
      if not workOnce():
        wait(pool.wake, pool.lock)
    release(pool.lock)

proc workerEntry(arg: pointer): pointer {.noconv.} =
  workerLoop(cast[int](arg))
  nil

proc startPool() =
  ensureLock()
  when threadBudget > 1:
    for t in 0 ..< threadBudget - 1:
      var a: PthreadAttr
      discard pthread_attr_init(addr a)
      discard pthread_attr_setstacksize(addr a, workerStack)
      if pthread_create(addr workers[t], addr a, workerEntry, cast[pointer](t + 1)) != 0:
        quit("rqsl could not start its worker threads", 2)
      discard pthread_attr_destroy(addr a)
  poolStarted = true

proc stopPool*() =
  discard

# threads wait for others to finish for consistent outputs
proc parallelFor*(n: int; body: Body; ctx: pointer) =
  if n <= 0: return
  when threadBudget <= 1:
    for i in 0 ..< n: body(ctx, i)
  else:
    if not poolStarted: startPool()
    var job = Job(body: body, ctx: ctx, n: n)
    job.next.store(0)
    acquire(pool.lock)
    pool.jobs.add addr job
    broadcast(pool.wake)
    broadcast(pool.done)
    release(pool.lock)
    let mine = runPieces(addr job)
    acquire(pool.lock)
    job.finished += mine
    while job.finished < n or job.users > 0:
      wait(pool.done, pool.lock)
    prune()
    var k = 0
    for j in pool.jobs:
      if j != addr job:
        pool.jobs[k] = j
        inc k
    pool.jobs.setLen(k)
    release(pool.lock)

proc submitTask*(body: Body; ctx: pointer; i: int) =
  when threadBudget <= 1:
    body(ctx, i)
  else:
    if not poolStarted: startPool()
    let job = cast[ptr Job](allocShared0(sizeof(Job)))
    job.body = body
    job.ctx = ctx
    job.n = 1
    job.task = true
    job.base = i
    job.next.store(0)
    acquire(pool.lock)
    pool.jobs.add job
    broadcast(pool.wake)
    broadcast(pool.done)
    release(pool.lock)

proc notifyAll*() =
  ensureLock()
  acquire(pool.lock)
  broadcast(pool.done)
  release(pool.lock)

proc helpUntil*(ready: proc (): bool {.gcsafe.}) =
  if not poolStarted: startPool()
  acquire(pool.lock)
  while not ready():
    if not workOnce():
      if ready(): break
      wait(pool.done, pool.lock)
  release(pool.lock)

proc lowerTo*(a: var Atomic[int]; v: int) =
  var cur = a.load
  while v < cur:
    if a.compareExchange(cur, v): break
