import std/[json, strutils]

const someName = "\\bullet"
const innerMark = "000000"
const families = {"small": "idx", "underparen": "node", "underbrack": "edge", "overbrack": "weight",
                  "underbrace": "spawn"}
const accessKinds* = ["IndexAccess", "MultiAccess", "NodeAccess", "EdgeAccess", "WeightAccess", "SpawnAccess"]
const positionFields = {"IndexAccess": "index", "NodeAccess": "node", "EdgeAccess": "edge",
                        "WeightAccess": "weight", "SpawnAccess": "spawn"}

proc isSomeName*(name: string): bool =
  name.startsWith(someName) and name[someName.len .. ^1].allCharsInSet({'0'..'9'})

proc familyOf*(style: string): string =
  for (s, f) in families:
    if s == style: return f
  ""

proc isAccess*(j: JsonNode): bool =
  j != nil and j.kind == JObject and j{"_type"}.getStr in accessKinds

proc namesSome*(j: JsonNode): bool =
  if j.isNil: return false
  case j.kind
  of JObject:
    if isSomeName(j{"name"}.getStr): return true
    for _, v in j:
      if namesSome(v): return true
  of JArray:
    for v in j:
      if namesSome(v): return true
  else: discard
  false

proc renamed(j: JsonNode; family: string): JsonNode =
  case j.kind
  of JObject:
    let t = j{"_type"}.getStr
    let fam = if t == "StyledVar": familyOf(j{"style"}.getStr)
              elif j.hasKey("type") and not j.hasKey("_type"): j{"type"}.getStr
              else: family
    result = newJObject()
    for k, v in j:
      var inner = ""
      for (a, field) in positionFields:
        if a == t and field == k: inner = field.replace("index", "idx")
      result[k] = renamed(v, inner)
    let nm = j{"name"}.getStr
    if isSomeName(nm): result["name"] = %(fam & innerMark & nm[someName.len .. ^1])
  of JArray:
    result = newJArray()
    for v in j: result.add renamed(v, family)
  else: result = j

proc someOf*(j: JsonNode): JsonNode =
  %*{"_type": "SomeOf", "all": {"_type": "Set", "elements": [renamed(j, "")]}}

proc shownSome*(msg: string): string =
  result = msg
  for (_, f) in families: result = result.replace(f & innerMark, someName)
