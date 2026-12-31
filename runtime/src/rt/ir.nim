import std/[json, sets]

const usedWithMark* = "\\triangleright "
const overListsMark* = "\\llparenthesis "
var watchedFuncs*: HashSet[string]

const textClasses* = ["Word", "Alpha", "Lower", "Upper", "Punct", "Alone", "Hex", "Tab", "Whitespace", "Newline"]

type
  BinOp* = enum
    boAdd = "+", boSub = "-", boMul = "*", boDiv = "/", boPow = "^", boMod = "mod",
    boOdot = "\\odot",
    boOtimes = "\\otimes",
    boBoxdot = "\\boxdot",
    boCross = "\\bold{times}",
    boCup = "\\cup",
    boCap = "\\cap",
    boUplus = "\\uplus",
    boSetminus = "\\setminus",
    boSqcap = "\\sqcap"

  RelOp* = enum
    roEq = "=", roNe = "\\neq", roLt = "<", roGt = ">", roLe = "\\leq", roGe = "\\geq",
    roIn = "\\in", roNotIn = "\\notin", roNi = "\\ni",
    roSubset = "\\subset", roSubsetEq = "\\subseteq", roSupset = "\\supset",
    roSupsetEq = "\\supseteq",

    roSim = "\\sim"

  LogicOp* = enum
    loAnd = "\\land", loOr = "\\lor", loXor = "\\oplus"

  IntForm* = enum
    ifDefinite
    ifLine
    ifRegion

  NodeKind* = enum
    nNum
    nSym
    nStyled
    nStr
    nBin
    nRel
    nLogic
    nMerge
    nNot
    nNeg
    nCall
    nFrac
    nSqrt
    nRoot
    nIndex
    nSum
    nProd
    nBigLogic
    nBigFold
    nMatrix
    nIdentity
    nNorm
    nInner
    nTranspose
    nAbs
    nFloor
    nCeil
    nRound
    nFact
    nBinom
    nCases
    nTuple
    nParens
    nCard
    nCharLen
    nAccess
    nBrace
    nBold
    nGraphSet
    nEdge
    nNodeId
    nLimit
    nIntegral
    nNabla
    nPath
    nWhen
    nFallback
    nUnsupported
    nTypedAs

  Step* = object
    fam*: string
    name*: string
    lit*: int64
    pos*: Node
    cons*: Node
    bare*: bool
    positions*: bool
    range*: bool
    runs*: bool

  Node* = ref object
    case kind*: NodeKind
    of nNum:
      num*: float64
      isInt*: bool
      decimal*: bool
      ival*: int64
      ivalOk*: bool
      bigText*: string
      written*: string
    of nSym:
      sym*: string
    of nStyled:
      style*, sname*: string
    of nStr:
      str*: string
      isText*: bool
    of nBin:
      bop*: BinOp
      bopText*: string
    of nRel:
      rop*: RelOp
      ropText*: string
      descJ*: JsonNode
    of nLogic:
      lop*: LogicOp
    of nNot, nNeg, nSqrt, nAbs, nFact, nCard, nCharLen, nParens:
      discard
    of nCall:
      fname*: string
      power*, base*: Node
      times*: Node
    of nFrac, nRoot, nBinom, nMerge:
      discard
    of nIndex:
      discard
    of nSum, nProd, nBigLogic, nBigFold:
      iterVar*: string
      bigLop*: LogicOp
      foldOp*: BinOp

    of nFloor, nCeil, nRound:
      asInt*: bool
    of nTuple:
      inPlaceTemplate*: bool
    of nFallback, nCases:
      discard
    of nMatrix:
      rowLens*: seq[int]
    of nTypedAs:
      taNames*, taTypes*: seq[string]
    of nIdentity, nNorm, nInner, nTranspose:
      discard
    of nAccess:
      steps*: seq[Step]
    of nBrace:
      slots*: seq[Node]
      given*: seq[Node]
    of nBold:
      discard
    of nGraphSet:
      discard
    of nEdge:
      relOp*: string
      directed*: bool
    of nNodeId:
      discard
    of nLimit:
      limVar*: string
      side*: int
      limSet*: string
    of nIntegral:
      intVar*: string
      intForm*: IntForm
      intVars*: seq[string]
      intDiffs*: seq[string]
      intBox*: int
      intMethod*: string
      intOpts*: Node
    of nNabla:
      nablaOp*: string
      nablaVars*: seq[string]
    of nPath:
      pathRound*: bool
    of nWhen:
      whenParens*: bool
    of nUnsupported:
      what*: string
      refusal*: string
      sign*: string
      sides*: seq[Node]
    bareSub*: bool
    inBrackets*: bool
    held*: bool
    bracketed*: bool
    inParens*: bool
    listBeside*: string
    juxt*: bool
    beside*: bool
    oneValue*: bool
    code*: pointer
    parTerms*: bool
    parOperands*: bool
    parFine*: bool
    kids*: seq[Node]

  StmtKind* = enum
    sVar
    sFunc
    sOutput
    sDescribe
    sTokens
    sData
    sSystem

  Stmt* = object
    case kind*: StmtKind
    of sVar:
      name*, varType*: string
      body*: Node
      isTemplate*: bool
    of sFunc:
      fnName*: string
      params*: seq[string]
      paramTypes*: seq[string]
      fnBody*: Node
      returnType*: string
    of sOutput:
      exprs*: seq[Node]
      shown*: seq[string]
    of sDescribe:
      describe*: JsonNode
    of sTokens:
      tokenNames*: seq[string]
    of sData:
      dataOp*: string
      dataFile*: string
      dataName*: string
    of sSystem:
      sysName*: string
      sysJson*: JsonNode

  Program* = object
    stmts*: seq[Stmt]
    unused*: seq[Stmt]
    graph*: seq[seq[int]]
    stmtKeys*: seq[string]
    graphProblem*: string
    seeds*: seq[uint64]

proc leaf*(k: NodeKind): Node = Node(kind: k)

proc unsupported*(what: string): Node = Node(kind: nUnsupported, what: what)

proc foldName*(op: BinOp): string =
  case op
  of boOdot: "\\bigodot"
  of boCup: "\\bigcup"
  of boCap: "\\bigcap"
  of boUplus: "\\biguplus"
  of boSqcap: "\\bigsqcap"
  else: "\\bigotimes"

proc isBareIdentity*(k: Node): bool =
  k != nil and k.kind == nStyled and k.style == "mathbb" and k.sname == "I"
