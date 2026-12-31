import std/strutils

const builtinNames* = [
  "\\sin", "\\cos", "\\tan", "\\cot", "\\sec", "\\csc", "\\arcsin", "\\arccos", "\\arctan",
  "\\sinh", "\\cosh", "\\tanh", "\\exp", "\\ln", "\\log", "\\lg", "\\iota", "\\min", "\\max",
  "\\Gamma", "\\mathcal{N}", "\\mathcal{U}", "\\mathcal{B}", "\\mathcal{E}", "\\mathcal{G}",
  "\\mathcal{P}", "\\operatorname{sample}", "\\operatorname{evalrec}", "\\operatorname{eval}",
  "\\mathds{E}", "\\mathds{I}", "\\operatorname{Var}", "\\operatorname{variance}",
  "\\det", "\\operatorname{dim}", "\\dim",
  "\\operatorname{transpose}", "\\operatorname{inv}", "\\operatorname{rref}",
  "\\operatorname{rank}", "\\ker", "\\operatorname{ker}", "\\operatorname{null}",
  "\\operatorname{nullspace}", "\\operatorname{im}", "\\operatorname{col}",
  "\\operatorname{image}", "\\operatorname{colspace}", "\\operatorname{solve}",
  "\\operatorname{proj}", "\\operatorname{cross}", "\\operatorname{line}", "\\operatorname{plane}",
  "\\operatorname{diag}", "\\operatorname{trace}", "\\operatorname{tr}",
  "\\operatorname{scan}",
  "\\operatorname{revscan}", "\\operatorname{translate}", "\\operatorname{concat}",
  "\\operatorname{median}", "\\operatorname{Med}",
  "\\operatorname{mode}", "\\operatorname{Cov}", "\\operatorname{cov}", "\\operatorname{Pearson}",
  "\\operatorname{pearson}", "\\operatorname{Cor}", "\\operatorname{cor}",
  "\\operatorname{Spearman}", "\\operatorname{spearman}", "\\operatorname{KendallA}",
  "\\operatorname{kendallA}", "\\operatorname{KendallB}", "\\operatorname{kendallB}",
  "\\operatorname{KendallC}", "\\operatorname{kendallC}", "\\operatorname{pvalue}", "\\chi",
  "\\operatorname{chisq}", "\\operatorname{ANOVA}", "\\operatorname{MANOVA}",
  "\\operatorname{percentile}", "\\operatorname{Percentile}", "\\operatorname{IQR}",
  "\\operatorname{iqr}", "\\operatorname{skewness}", "\\operatorname{kurtosis}", "\\Pr",
  "\\operatorname{pdf}", "\\operatorname{cdf}", "\\operatorname{check}",
  "\\operatorname{mod}", "\\bmod", "\\operatorname{erf}", "\\operatorname{neighbors}"]

type Takes = tuple[least, most: int; what: string]

proc takes(name: string): Takes =
  const any = int.high
  case name
  of "\\sin", "\\cos", "\\tan", "\\cot", "\\sec", "\\csc", "\\arcsin", "\\arccos", "\\sinh", "\\cosh", "\\tanh",
     "\\exp", "\\ln", "\\log", "\\lg", "\\Gamma", "\\operatorname{erf}": (1, 1, "one number")
  of "\\arctan": (1, 2, "one number, or two, \\arctan(y, x)")
  of "\\iota": (1, 1, "one number, \\iota(n), and gives the list (1, 2, ..., n)")
  of "\\min", "\\max": (1, any, "numbers, or one list of them")
  of "\\operatorname{mod}", "\\bmod": (2, 2, "two numbers")
  of "\\mathcal{N}": (2, 2, "the mean and the variance, \\mathcal{N}(\\mu, \\sigma^{2})")
  of "\\mathcal{U}": (2, 2, "the ends of its interval, \\mathcal{U}(a, b)")
  of "\\mathcal{B}": (1, 1, "the probability of a 1, \\mathcal{B}(p)")
  of "\\mathcal{E}": (1, 1, "its rate, \\mathcal{E}(\\lambda)")
  of "\\mathcal{P}": (1, 1, "its rate, \\mathcal{P}(\\lambda)")
  of "\\operatorname{sample}": (1, 2, "a distribution or a list, and how many to draw (or none, for one)")
  of "\\operatorname{pdf}", "\\operatorname{cdf}": (2, 2, "a number and a distribution, " & name & "(x, D)")
  of "\\mathds{E}", "\\operatorname{Var}", "\\operatorname{variance}": (1, 1, "one list or one distribution")
  of "\\mathds{I}": (1, 1, "one truth value")
  of "\\det", "\\operatorname{transpose}", "\\operatorname{inv}", "\\operatorname{rref}", "\\ker", "\\operatorname{ker}",
     "\\operatorname{null}", "\\operatorname{nullspace}", "\\operatorname{im}", "\\operatorname{col}",
     "\\operatorname{image}", "\\operatorname{colspace}", "\\operatorname{trace}", "\\operatorname{tr}": (1, 1, "one matrix")
  of "\\operatorname{rank}": (1, any, "one matrix, or its rows")
  of "\\operatorname{proj}": (1, 1, "one vector v, \\operatorname{proj}_{U}(v)")
  of "\\mathcal{G}": (2, 2, "a shape and a scale, \\mathcal{G}_{\\texttt{scale}}(k, \\theta), or a shape and a rate, " &
                           "\\mathcal{G}_{\\texttt{rate}}(\\alpha, \\beta)")
  of "\\operatorname{diag}": (1, 1, "one list or one matrix")
  of "\\operatorname{solve}": (1, 2, "(A, b) or the augmented matrix (A | b)")
  of "\\operatorname{cross}": (2, 2, "two lists of three numbers")
  of "\\operatorname{line}": (2, 2, "(point, direction)")
  of "\\operatorname{plane}": (2, 3, "(point, normal) or (point, v1, v2)")
  of "\\operatorname{dim}", "\\dim", "\\operatorname{median}", "\\operatorname{Med}", "\\operatorname{mode}",
     "\\operatorname{IQR}", "\\operatorname{iqr}", "\\operatorname{skewness}", "\\operatorname{kurtosis}": (1, 1, "one list")
  of "\\operatorname{Cov}", "\\operatorname{cov}", "\\operatorname{Pearson}", "\\operatorname{pearson}",
     "\\operatorname{Cor}", "\\operatorname{cor}", "\\operatorname{Spearman}", "\\operatorname{spearman}",
     "\\operatorname{KendallA}", "\\operatorname{kendallA}", "\\operatorname{KendallB}", "\\operatorname{kendallB}",
     "\\operatorname{KendallC}", "\\operatorname{kendallC}": (2, 2, "two lists")
  of "\\operatorname{pvalue}": (2, 2, "a correlation and the number of samples")
  of "\\operatorname{percentile}", "\\operatorname{Percentile}": (2, 2, "a list and a percentage")
  of "\\operatorname{chisq}", "\\chi": (1, 2, "the observed counts, and the expected ones (or none: the same for each)")
  of "\\operatorname{ANOVA}", "\\operatorname{MANOVA}": (2, any, "two groups or more, each a list")
  of "\\operatorname{neighbors}": (2, 2, "a graph and a node of it, \\operatorname{neighbors}(GRAPH, NODE)")
  else: (0, any, "")

proc wrongCount*(name: string; given: int): string =
  let (least, most, what) = takes(name)
  if given in least .. most: return ""
  name & " takes " & what & "; it is given " & $given & " argument" & (if given == 1: "" else: "s") & "."

const placeholderStyles* = ["small", "underparen", "underbrack", "overbrack", "underbrace"]

proc splitStyled*(name: string; style, inner: var string): bool =
  if name.len < 4 or name[0] != '\\' or name[^1] != '}': return false
  let b = name.find('{')
  if b < 2: return false
  for c in name[1 ..< b]:
    if c notin {'a'..'z', 'A'..'Z'}: return false
  style = name[1 ..< b]
  inner = name[b + 1 .. ^2]
  true

proc isBarePlaceholder(name: string): bool =
  for pre in ["idx", "node", "edge", "weight"]:
    if name.startsWith(pre) and name[pre.len .. ^1].allCharsInSet({'0'..'9'}): return true
  false

proc reservedFor*(name: string): string =
  case name
  of "\\pi": return "the number π"
  of "\\mathrm{e}": return "the number e"
  of "\\infty": return "infinity"
  of "\\mathrm{i}": return "the imaginary unit"
  of "\\varnothing": return "none, the absence of a value"
  of "\\emptyset": return "the empty list"
  of "\\top": return "true"
  of "\\bot": return "false"
  of "\\nabla": return "the gradient, divergence, curl and Laplacian"
  of "\\mathrm{d}": return "the d of an integral, as in \\mathrm{d}x"
  of "\\mathsf{T}": return "the transpose, as in LIST^{\\mathsf{T}}"
  of "\\mathbb{N}": return "the set of the natural numbers (1, 2, 3, ...)"
  of "\\mathbb{W}": return "the set of the whole numbers (0, 1, 2, ...)"
  of "\\mathbb{Z}": return "the set of the integers"
  of "\\mathbb{Q}": return "the set of the rational numbers"
  of "\\mathbb{R}": return "the set of the real numbers"
  of "\\mathbb{I}": return "the identity matrix"
  else: discard
  if name.startsWith("\\mathcal{") and name in builtinNames: return "a built-in distribution"
  if name in builtinNames: return "a built-in function"
  if name.startsWith("\\operatorname{"):
    return "the built-in functions (a program's own function is written in another style, \\mathrm{" &
           name["\\operatorname{".len .. ^2] & "})"
  var style, inner: string
  if splitStyled(name, style, inner) and style in placeholderStyles:
    return "positions, as in LIST_{\\" & style & "{" & inner & "}}"
  if isBarePlaceholder(name):
    return "positions, as in LIST_{\\small{" & name & "}}"
  ""
