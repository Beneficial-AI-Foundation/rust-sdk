/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Defs.Meta
public import Defs.Sampling
public import Defs.Skill
public import Proofs.Defs.McpHeaders
public import Proofs.Defs.MetadataResolver
public import Proofs.Defs.Text

@[expose] public section

/-!
# Definitions for the internal x-mcp-header annotation statements (PA01–PA10, PAC1–PAC5)

The definitions of the statements about `extract_name` (PA08), `primitive_to_string` (PA09),
`property_annotations` (PA02), `collect_property_annotations` (PA03), `param_header_annotations`
(PA04), `value_at` (PA10), `validate_param_header_annotations` (PA01),
`has_off_chain_annotation` (PA05), `schema_map_has_off_chain_annotation` (PA06) and
`subschema_has_off_chain_annotation` (PA07) of `crates/rmcp/src/transport/common/mcp_headers.rs`
and their companions PAC1–PAC5. Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on
2026-12-28; signed off by the spec owner (Hoang Le Truong) on 2026-12-28 with the statements
(decision PAD18) as the definitions section of the draft `formal/specs/Drafts/ParamHeaders.lean` at
`c186c76`, from which the definitions and their docstrings are copied byte for byte (checked
mechanically). Used only by internal statements, proved in
`formal/proofs/Proofs/Transport/McpHeaders/ParamHeaders.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/Common/McpHeaders.lean`, hence a `Proofs` module (human
decisions 2026-11-24 and PAD15), Lean namespace `Defs.ParamHeaders`. A bare line number is a line of
`mcp_headers.rs` at upstream `7caec76`.

Reused, not copied: `Defs.utf8Bytes` (`specs/Defs/Bytes.lean`); from `Defs.Skill`
(`specs/Defs/Skill.lean`): `UsizeFits` (a string of at most `usize::MAX` bytes) and `mapLookup` (the
value of the first entry with a key); from `Defs.Meta` (`specs/Defs/Meta.lean`): `JsonObject`
(`serde_json::Map<String, Value>`) and `KeysFit` (every key of a map fits);
`Defs.Sampling.MessageFits` (a text of at most `isize::MAX` bytes); `Defs.McpHeaders.isTchar` (G02,
the RFC 9110 `tchar`); `Defs.MetadataResolver.asciiToLower` (`u8::to_ascii_lowercase`, N11);
`Defs.Text.textOf` (the Lean `String` of UTF-8 bytes, TRD16). Written from the Rust source, the
`serde_json` source (1.0.157; the cited parts read the same in 1.0.158, pin SJ2) and the std
documentation. Trusted names used (`formal/trusted/Rmcp/`): the model types
`serde_json.value.Value`, `serde_json.number.Number` (the variant `Value.Number`, PA09) and
`serde_json.map.Map` (its field `entries`); `ExtModel.jsonNumberText` (PA09, the model of
`Display for Number`) and `ExtModel.strDebug` (PA01, the `Debug` text of a `str`, as in the model of
`prim::type_message`). From the Aeneas library: `alloc.vec.Vec` and its `Slice` (`Value.Array`,
`ScanStep.item`), `Aeneas.Data.ListN.ListN` (the items of a `Vec`, through `Value.Array`),
`core.result.Result` (`validationResult`), `U8`, `Str` and `Usize.max`. From the translation
(`formal/translation/Rmcp/Types.lean`): the type `PropertyAnnotation`
(`Annotation.ofPropertyAnnotation`). -/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.ParamHeaders

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits mapLookup)
open Defs.Meta (JsonObject KeysFit)
open Defs.Sampling (MessageFits)
open Defs.McpHeaders (isTchar)
open Defs.MetadataResolver (asciiToLower)
open Defs.Text (textOf)
open serde_json.value (Value)
open Aeneas.Data.ListN (ListN)
open rmcp.transport.common.mcp_headers (PropertyAnnotation)

/-! ### Values inside a value, and the size premises -/

mutual
/-- **The values strictly inside a value**, in pre-order: for an array, each item followed by the
values inside it, in order; for an object, the value of each entry followed by the values inside it,
in the order of `entries`; nothing for `null`, a boolean, a number or a string. Keys are not values.
-/
def innerValues : Value → List Value
  | .Array ⟨⟨_, items, _⟩⟩ => itemValues items
  | .Object ⟨entries⟩ => entryValues entries
  | _ => []

/-- The items of an array and the values inside them (`innerValues`). -/
def itemValues : {n : Nat} → ListN Value n → List Value
  | _, .nil => []
  | _, .cons v vs => (v :: innerValues v) ++ itemValues vs

/-- The values of the entries of an object and the values inside them (`innerValues`). -/
def entryValues : List (String × Value) → List Value
  | [] => []
  | (_, v) :: rest => (v :: innerValues v) ++ entryValues rest
end

/-- **Every value inside `v`, `v` included** (`v` first, then `innerValues v`). -/
def subvalues (v : Value) : List Value := v :: innerValues v

/-- **Premise (K): every key fits.** Every key of every object inside `v` (`v` included) has at most
`usize::MAX` UTF-8 bytes (`Defs.Meta.KeysFit`), the bound under which the models of `String::deref`
and `String::as_str` (`trusted/Rmcp/FunsExternal.lean`, `String::as_bytes`) do not fail. The models
of `Map::get` and `Map::contains_key` borrow each key they compare (`Borrow<str> for String`), and
the off-chain scan reads each key it visits with `as_str` (patched line 304). Sufficient, not exact:
a call compares or reads only some of the keys. Every Rust value meets it (a Rust `String` has at
most `isize::MAX` bytes). -/
def KeysFitIn (v : Value) : Prop :=
  ∀ m, Value.Object m ∈ subvalues v → KeysFit m

/-- **Premise (T): every key and every string fits.** `KeysFitIn v`, and every string inside `v` has
at most `usize::MAX` bytes, the bound of the model of `Value::as_str` (`String::as_str`).
Sufficient, not exact. Every Rust value meets it. -/
def TextsFitIn (v : Value) : Prop :=
  KeysFitIn v ∧ ∀ s, Value.String s ∈ subvalues v → UsizeFits s

/-! ### `value_get` (hunk G) and PA10 `value_at` -/

/-- **The member of a value under a key given by its bytes** (`value_get`, hunk G, patched lines
57–62: `match value.as_object() { Some(map) => map.get(key), None => None }`, the body of
`Value::get` with a `&str` key, `serde_json` `src/value/index.rs` lines 83–89): for an object, the
value of the first entry whose key has exactly the bytes `key` (`Map::get`, `src/map.rs` lines
83–89: for a Rust map, whose keys are distinct, the value stored under the key); `none` for an
object without such an entry and for every other value. Byte comparison: letter case and spaces
count, nothing is trimmed (O15). -/
def member (v : Value) (key : List U8) : Option Value :=
  match v with
  | .Object m => (m.entries.find? fun e => decide (utf8Bytes e.1 = key)).map Prod.snd
  | _ => none

/-- **The value at a path of keys** (PA10 `value_at`, lines 152–154:
`path.iter().try_fold(arguments, |value, key| value.get(key))`): the member lookup (`member`) of
each key in turn, starting from `v`; `none` as soon as a key is missing or the current value is not
an object (an array included, also for a key that reads as an index: O15); the empty path gives `v`
itself. -/
def valueAt (v : Value) : List (List U8) → Option Value
  | [] => some v
  | key :: rest => (member v key).bind fun w => valueAt w rest

/-! ### PA09 `primitive_to_string` -/

/-- **The SEP-2243 text of a JSON primitive** (PA09 `primitive_to_string`, lines 49–56): a string as
it is (`s.clone()`, line 51; letter case and spaces kept), a boolean as `true` or `false`
(`b.to_string()`, line 52; `Display for bool`, `core/src/fmt/mod.rs` lines 2910–2914), a number as
`ExtModel.jsonNumberText` (`n.to_string()`, line 53: the model of `Display for Number`, the decimal
integers and, for a float, the opaque `ExtModel.f64JsonText`; O9), and `none` for `null`, an array
and an object (line 54). -/
def primitiveText : Value → Option String
  | .String s => some s
  | .Bool b => some (if b then "true" else "false")
  | .Number n => some (ExtModel.jsonNumberText n)
  | _ => none

/-! ### PA08 `extract_name` -/

/-- **`NAME_FROM_NAME`** (line 21): the methods whose `Mcp-Name` is `params.name`, in the Rust
order. A restatement of the Rust table. -/
def nameFromName : List String := ["tools/call", "prompts/get"]

/-- **`NAME_FROM_URI`** (lines 23–27): the methods whose `Mcp-Name` is `params.uri`, in the Rust
order. A restatement of the Rust table. -/
def nameFromUri : List String :=
  ["resources/read", "resources/subscribe", "resources/unsubscribe"]

/-- **`NAME_FROM_TASK_ID`** (line 31): the methods whose `Mcp-Name` is `params.taskId`, in the Rust
order. A restatement of the Rust table. -/
def nameFromTaskId : List String := ["tasks/get", "tasks/update", "tasks/cancel"]

/-- **The member that holds the name of a method** (lines 36–44): `name` for a method of
`nameFromName`, `uri` for one of `nameFromUri`, `taskId` for one of `nameFromTaskId`, `none` for
every other method. The method is compared with the elements byte for byte (`contains` of a
`&[&str]`, `str` equality; hunk N: `matches!` on the same literals), so a method with another letter
case or with a space at an end has no member (O8). The three tables are disjoint, so the order of
the tests does not matter. A restatement of the Rust tables; what it adds is the byte comparison. -/
def nameKey (method : List U8) : Option String :=
  if method ∈ nameFromName.map utf8Bytes then some "name"
  else if method ∈ nameFromUri.map utf8Bytes then some "uri"
  else if method ∈ nameFromTaskId.map utf8Bytes then some "taskId"
  else none

/-- **The `Mcp-Name` of a request** (PA08 `extract_name`, lines 34–46): `none` without `params`
(line 35); otherwise, for a method with a member (`nameKey`), the string stored under it in `params`
(`member`) as it is (`as_str`, then `str::to_owned`, line 45: letter case and spaces kept, the empty
string included); `none` for a method without a member (line 43), for `params` that are not an
object, for a missing member and for a member that is not a string (O8). -/
def extractName (method : List U8) (params : Option Value) : Option String :=
  match params, nameKey method with
  | some p, some key =>
    match member p (utf8Bytes key) with
    | some (.String s) => some s
    | _ => none
  | _, _ => none

/-! ### PA02, PA03: the properties chain and its annotations -/

/-- A path of property names from the schema root, each name as its UTF-8 bytes (the `&str` elements
of `path: Vec<&str>`, line 106). -/
abbrev Path : Type := List (List U8)

mutual
/-- **The properties reached through a `properties` value**, each with its path (PA03, lines
123–137): `pre` is the path of the schema that holds the `properties` key. For an object, its
entries in the order of `entries` (`chainOfEntries`); for any other value, none (line 123: only an
object is iterated; an array of schemas is not, O1). -/
def chainOfProperties (pre : Path) : Value → List (Path × Value)
  | .Object ⟨entries⟩ => chainOfEntries pre entries
  | _ => []

/-- **The properties of a `properties` map, in pre-order** (lines 126–137): for each entry
`(prop, schema)` in the order of the list, first the property itself, with its path `pre ++ [prop]`
(line 127), then the properties reached through its own `properties` key (`chainBelow`, line 135),
then the next entries. The schema of a property can be any value. -/
def chainOfEntries (pre : Path) : List (String × Value) → List (Path × Value)
  | [] => []
  | (prop, schema) :: rest =>
    (pre ++ [utf8Bytes prop], schema) :: chainBelow (pre ++ [utf8Bytes prop]) schema ++
      chainOfEntries pre rest

/-- **The properties reached below a property schema** (line 135:
`collect_property_annotations(schema.get("properties"), ..)`): for an object, those reached through
the value of its first entry with the key `properties` (`chainBelowEntries`); for any other value,
none (`Value::get` of a non-object is `None`). -/
def chainBelow (path : Path) : Value → List (Path × Value)
  | .Object ⟨entries⟩ => chainBelowEntries path entries
  | _ => []

/-- The first entry with the key `properties` (`Map::get`, the first entry with an equal key), and
the properties reached through its value (`chainOfProperties`); none if no entry has the key. -/
def chainBelowEntries (path : Path) : List (String × Value) → List (Path × Value)
  | [] => []
  | (key, v) :: rest =>
    if key = "properties" then chainOfProperties path v else chainBelowEntries path rest
end

/-- **The properties reached through an optional `properties` value** (the argument
`properties: Option<&Value>` of PA03, line 119): none for `None`. -/
def chainUnder (pre : Path) : Option Value → List (Path × Value)
  | some v => chainOfProperties pre v
  | none => []

/-- **An `x-mcp-header` annotation** (`PropertyAnnotation`, lines 102–109): the path of property
names from the root to the annotated property, the property's schema and the annotation's value, any
JSON value (O3). -/
structure Annotation where
  /-- The property names from the root, as bytes (`path: Vec<&str>`). -/
  path : Path
  /-- The schema of the annotated property (`schema: &Value`). -/
  schema : Value
  /-- The value of its key `x-mcp-header` (`header: &Value`). -/
  header : Value

/-- The `Annotation` of a translated `PropertyAnnotation`: the bytes of the path elements, the
schema and the header. -/
def Annotation.ofPropertyAnnotation (a : PropertyAnnotation) : Annotation :=
  ⟨a.path.val.map (·.val), a.schema, a.header⟩

/-- **The annotation of a reached property, if it has one** (lines 128–134, hunk C
`push_property_annotation`): when the schema has the key `x-mcp-header` (`member`, the first entry
with the key), the annotation with the property's path, its schema and that value. -/
def annotationAt (p : Path × Value) : Option Annotation :=
  (member p.2 (utf8Bytes "x-mcp-header")).map fun header => ⟨p.1, p.2, header⟩

/-- **The annotations under a `properties` value** (PA03): those of the reached properties
(`chainUnder`), in the same pre-order. -/
def annotationsUnder (pre : Path) (properties : Option Value) : List Annotation :=
  (chainUnder pre properties).filterMap annotationAt

/-- **The annotations of an input schema** (PA02 `property_annotations`, lines 112–116): those under
the root's `properties` value (`mapLookup`, `input_schema.get("properties")`, line 114), from the
empty path. So: every property reached from the root through `properties` members alone whose schema
has the key `x-mcp-header`, in pre-order (a property before the properties nested in it), each
`properties` map in the order of its `entries` (for a Rust map, ascending byte order of the keys;
O5). A key `x-mcp-header` of the root itself, an annotation inside a `properties` value that is not
an object (O1), and annotations reached through any other key (`items`, `$defs`, ...) are not
collected. -/
def annotations (inputSchema : JsonObject) : List Annotation :=
  annotationsUnder [] (mapLookup inputSchema "properties")

/-- **Premise (C) of PA03: the chain fits** in the vectors of the Aeneas library (Lean only): every
reached property's path (the prefix `pre` included) has at most `usize::MAX` names (the `Vec::push`
of line 127), and `out`, of `outLength` elements, with the annotations appended has at most
`usize::MAX` elements (the `Vec::push` of line 129). Accepted by human decision PAD13. Every Rust
value meets it: each reached property is a distinct `Value` in memory, each name the recursion adds
to a path is a distinct key, and the names of `pre` and the elements already in `out` are elements
of vectors in memory, so their number is below the size of the target's address space, far below
`usize::MAX`. -/
def ChainFits (pre : Path) (properties : Option Value) (outLength : Nat) : Prop :=
  (∀ p ∈ chainUnder pre properties, p.1.length ≤ Usize.max) ∧
    outLength + (annotationsUnder pre properties).length ≤ Usize.max

/-- **Premise (C) of PA01, PA02, PA04 and PAC4**: `ChainFits` from the root, with the empty path and
the empty vector (lines 113–114). -/
def AnnotationsFit (inputSchema : JsonObject) : Prop :=
  ChainFits [] (mapLookup inputSchema "properties") 0

/-! ### PA04 `param_header_annotations` -/

/-- **The well-formed annotations as (path, header) pairs** (PA04 `param_header_annotations`, lines
141–149): of the annotations of PA02, in the same order, exactly those whose header is a non-empty
string (line 145: `Value::String(header) if !header.is_empty()`), each as its path and the bytes of
its header. Neither the token, the duplicate nor the type check of PA01 is applied, and nothing is
trimmed (O3). -/
def headerAnnotations (inputSchema : JsonObject) : List (Path × List U8) :=
  (annotations inputSchema).filterMap fun a =>
    match a.header with
    | .String h => if h = "" then none else some (a.path, utf8Bytes h)
    | _ => none

/-! ### PA05–PA07: the off-chain scan -/

/-- **How the off-chain scan treats the value of a key** (lines 208–217). -/
inductive KeyClass where
  /-- `x-mcp-header` (line 209): an annotation, off the chain unless the flag is set. -/
  | annotation
  /-- `properties` (line 210): a name-to-schema map that keeps the chain flag. -/
  | properties
  /-- `$defs`, `definitions`, `dependencies`, `dependentSchemas`, `patternProperties` (lines
  211–213): a name-to-schema map off the chain. -/
  | schemaMap
  /-- `default`, `const`, `enum`, `examples`, `dependentRequired` (line 215, the comment of line
  214): instance data or property names, not scanned. -/
  | instanceData
  /-- Every other key (line 216), unknown keys and keys that differ from `x-mcp-header` only in
  letter case included: a subschema off the chain. -/
  | subschema

/-- **The class of a key** (lines 208–217, the `match key.as_str()`; the keys compared byte for
byte, case-sensitive). A restatement of the Rust table. -/
def keyClass (key : String) : KeyClass :=
  if key = "x-mcp-header" then .annotation
  else if key = "properties" then .properties
  else if key ∈ ["$defs", "definitions", "dependencies", "dependentSchemas", "patternProperties"]
  then .schemaMap
  else if key ∈ ["default", "const", "enum", "examples", "dependentRequired"] then .instanceData
  else .subschema

mutual
/-- **An annotation off the chain in the entries of a schema object** (PA05, lines 207–218, the
`any` over `schema.iter()`): for some entry, in the order of `entries`, by the class of its key:
`x-mcp-header` when the flag `onChain` is not set; under `properties`, a member value of the map
with the same flag (`offChainInMap`); under the five map keys, a member value of the map off the
chain; under any other key but the five instance-data keys, the value as a subschema off the chain
(`offChainInValue`). -/
def offChainInEntries (onChain : Bool) : List (String × Value) → Bool
  | [] => false
  | (key, value) :: rest =>
    (match keyClass key with
      | .annotation => !onChain
      | .properties => offChainInMap onChain value
      | .schemaMap => offChainInMap false value
      | .instanceData => false
      | .subschema => offChainInValue false value) ||
      offChainInEntries onChain rest

/-- **An annotation off the chain in a name-to-schema map** (PA06, lines 222–227): for an object, in
the value of one of its entries, each a subschema with the flag `onChain` (`offChainInValue`; the
entry names are not tested); `false` for any other value (O1). -/
def offChainInMap (onChain : Bool) : Value → Bool
  | .Object ⟨entries⟩ => offChainInMapValues onChain entries
  | _ => false

/-- The `any` of PA06 over the values of the entries (`map.values()`). -/
def offChainInMapValues (onChain : Bool) : List (String × Value) → Bool
  | [] => false
  | (_, v) :: rest => offChainInValue onChain v || offChainInMapValues onChain rest

/-- **An annotation off the chain in a subschema** (PA07, lines 230–238): an object is scanned as a
schema with the flag `onChain` (`offChainInEntries`); an array item by item, each a subschema off
the chain, nested arrays included; any other value holds none (O1). -/
def offChainInValue (onChain : Bool) : Value → Bool
  | .Object ⟨entries⟩ => offChainInEntries onChain entries
  | .Array ⟨⟨_, items, _⟩⟩ => offChainInItems items
  | _ => false

/-- The `any` of PA07 over the items of an array, each off the chain (line 235). -/
def offChainInItems : {n : Nat} → ListN Value n → Bool
  | _, .nil => false
  | _, .cons v vs => offChainInValue false v || offChainInItems vs
end

/-- **An annotation off the chain in a schema object** (PA05 `has_off_chain_annotation`): the scan
of its entries (`offChainInEntries`). -/
def offChainInSchema (onChain : Bool) (schema : JsonObject) : Bool :=
  offChainInEntries onChain schema.entries

/-- **One step of the off-chain scan** (PAC3), from a value scanned with a chain flag to a value it
scans next, with its flag (lines 207–238): from an object, through an entry whose key is
`properties`, to each member value of its value if that value is an object, with the same flag;
through an entry with one of the five map keys, likewise, with the flag cleared; through an entry
with any other key but `x-mcp-header` and the five instance-data keys, to its value, with the flag
cleared; from an array, to each item, with the flag cleared. -/
inductive ScanStep : Bool → Value → Bool → Value → Prop
  /-- A member value of a `properties` map keeps the flag (line 210). -/
  | properties {onChain : Bool} {m : JsonObject} {key : String} {map : JsonObject} {prop : String}
      {w : Value} (hkey : keyClass key = .properties) (hentry : (key, Value.Object map) ∈ m.entries)
      (hmember : (prop, w) ∈ map.entries) :
      ScanStep onChain (.Object m) onChain w
  /-- A member value of one of the five name-to-schema maps clears it (lines 211–213). -/
  | schemaMap {onChain : Bool} {m : JsonObject} {key : String} {map : JsonObject} {prop : String}
      {w : Value} (hkey : keyClass key = .schemaMap) (hentry : (key, Value.Object map) ∈ m.entries)
      (hmember : (prop, w) ∈ map.entries) :
      ScanStep onChain (.Object m) false w
  /-- The value of any other scanned key clears it (line 216). -/
  | subschema {onChain : Bool} {m : JsonObject} {key : String} {w : Value}
      (hkey : keyClass key = .subschema) (hentry : (key, w) ∈ m.entries) :
      ScanStep onChain (.Object m) false w
  /-- An item of an array clears it (line 235). -/
  | item {onChain : Bool} {items : alloc.vec.Vec Value} {w : Value} (hitem : w ∈ items.val) :
      ScanStep onChain (.Array items) false w

/-- **The values the off-chain scan reaches** (PAC3): `ScanStep` repeated zero or more times. -/
inductive ScanReaches : Bool → Value → Bool → Value → Prop
  /-- The scanned value itself, with its flag. -/
  | refl (onChain : Bool) (v : Value) : ScanReaches onChain v onChain v
  /-- One step, then the values reached from there. -/
  | step {f : Bool} {v : Value} {g : Bool} {w : Value} {h : Bool} {u : Value}
      (hstep : ScanStep f v g w) (hreach : ScanReaches g w h u) : ScanReaches f v h u

/-! ### PA01 `validate_param_header_annotations` -/

/-- The message of a root annotation (line 165). -/
def rootMessage : String := "x-mcp-header must annotate a property, not the schema root"

/-- The message of an annotation off the chain (line 168). -/
def offChainMessage : String := "x-mcp-header must sit on a `properties`-only path from the root"

/-- **The path of a property as text** (line 172: `annotation.path.join(".")`): the names joined
with `.` (`Defs.Text.textOf` of each name's bytes; the names are UTF-8, as keys of a `Map`). A name
that holds `.` reads like two steps (O5). -/
def pathText (path : Path) : String := ".".intercalate (path.map textOf)

/-- The message of an annotation that is not a string (line 174, `format!` with `{prop}`). -/
def notStringMessage (prop : String) : String :=
  "property `" ++ prop ++ "`: x-mcp-header must be a string"

/-- The message of an empty annotation (line 177). -/
def emptyMessage (prop : String) : String :=
  "property `" ++ prop ++ "`: x-mcp-header must not be empty"

/-- The message of an annotation that is not an RFC 9110 token (lines 180–182; the header as
written, `{header}` by `Display for str`). -/
def notTokenMessage (prop header : String) : String :=
  "property `" ++ prop ++ "`: x-mcp-header `" ++ header ++ "` is not a valid HTTP token"

/-- The message of a duplicate annotation (lines 185–187; the later header as written, O4). -/
def duplicateMessage (prop header : String) : String :=
  "property `" ++ prop ++ "`: duplicate x-mcp-header `" ++ header ++ "` (case-insensitive)"

/-- **The `Debug` text of an `Option<&str>`** (`{other:?}`, line 194): `None`, or `Some(`, the
`Debug` text of the string (`ExtModel.strDebug`: in double quotes, `"` and `\` escaped, ...) and `)`
(the derived `Debug` of `Option`, `core/src/option.rs` line 592); the text that the helper
`ExtModel.optionStrDebug?` of the model of `prim::type_message` writes for the UTF-8 bytes of the
string. -/
def optionDebug : Option String → String
  | none => "None"
  | some t => "Some(" ++ ExtModel.strDebug t ++ ")"

/-- The message of an annotation on a property without a primitive type (lines 192–195; the `\` at
the end of the first line of the format string joins it to the second without the line break and the
indentation). -/
def typeMessage (prop : String) (other : Option String) : String :=
  "property `" ++ prop ++ "`: x-mcp-header requires a primitive type (string/integer/boolean), got "
    ++ optionDebug other

/-- **The `type` of a property schema, if it is a string** (line 189:
`annotation.schema.get("type").and_then(Value::as_str)`): the string stored under the first entry
with the key `type`; `none` without such an entry or when its value is not a string (a list of types
included, O6). -/
def schemaType (schema : Value) : Option String :=
  match member schema (utf8Bytes "type") with
  | some (.String t) => some t
  | _ => none

/-- The three primitive types (line 190: `Some("string" | "integer" | "boolean")`), compared byte
for byte (O6). -/
def primitiveTypes : List String := ["string", "integer", "boolean"]

/-- **The ASCII-lower-cased bytes of a string header** (line 184: `header.to_ascii_lowercase()`,
`str::to_ascii_lowercase`, `A`–`Z` to `a`–`z`, every other byte unchanged); the empty list for a
header that is not a string (not compared: PA01 refuses such a header first). -/
def lowerHeader (a : Annotation) : List U8 :=
  match a.header with
  | .String h => (utf8Bytes h).map asciiToLower
  | _ => []

/-- **The fault of one annotation**, given the annotations checked before it (`earlier`), in the
order of the checks of lines 172–197 (O7): a header that is not a string (line 173); the empty
string (line 176); a string with a character that is not an RFC 9110 `tchar` (line 179, G02
`isTchar`; a space at either end included, nothing is trimmed, O3); a header whose ASCII-lower-cased
bytes are those of an earlier annotation (line 184: the set `seen` holds the lower-cased headers of
the earlier annotations, each of which passed every check; O4); a schema whose `type` is not one of
`primitiveTypes` (lines 189–196, `other` the `type` text or `None`; O6). `none` if it passes. Each
fault is the message with the path text (`pathText`). -/
def annotationFault (earlier : List Annotation) (a : Annotation) : Option String :=
  match a.header with
  | .String h =>
    if h = "" then some (emptyMessage (pathText a.path))
    else if !h.toList.all isTchar then some (notTokenMessage (pathText a.path) h)
    else if earlier.any (fun b => lowerHeader b == lowerHeader a) then
      some (duplicateMessage (pathText a.path) h)
    else
      match schemaType a.schema with
      | some t => if t ∈ primitiveTypes then none else some (typeMessage (pathText a.path) (some t))
      | none => some (typeMessage (pathText a.path) none)
  | _ => some (notStringMessage (pathText a.path))

/-- **The first faulty annotation**: the fault (`annotationFault`) of the first annotation of the
list that has one, each checked against all annotations before it (`earlier ++` those of the list
already passed); `none` if no annotation has one (lines 171–198: the loop returns the first error
and checks no later annotation, O7). -/
def firstAnnotationFault : List Annotation → List Annotation → Option String
  | _, [] => none
  | earlier, a :: rest =>
    (annotationFault earlier a).or (firstAnnotationFault (earlier ++ [a]) rest)

/-- **The expected result of PA01** (lines 163–200), with its checks in the Rust order (O7), the
first failing one giving the error:
1. the root has the key `x-mcp-header` (line 164, `Map::contains_key`): `rootMessage`, whatever else
   the schema holds;
2. an annotation off the chain (line 167, `has_off_chain_annotation(input_schema, true)`, PA05):
   `offChainMessage`;
3. the first faulty annotation of PA02 (`firstAnnotationFault`): its message;
4. otherwise `Ok(())` (line 199). -/
def validationResult (inputSchema : JsonObject) : core.result.Result Unit String :=
  if (mapLookup inputSchema "x-mcp-header").isSome then .Err rootMessage
  else if offChainInSchema true inputSchema then .Err offChainMessage
  else
    match firstAnnotationFault [] (annotations inputSchema) with
    | some e => .Err e
    | none => .Ok ()

/-- **A schema that PA01 accepts** (PAC4), as one property: the root has no key `x-mcp-header`; no
annotation is off the chain (`offChainInSchema`; PAC3 characterises it); every annotation of PA02 is
a non-empty string of RFC 9110 `tchar`s on a property whose `type` is `string`, `integer` or
`boolean`; and the ASCII-lower-cased headers are pairwise distinct. -/
def ValidAnnotations (inputSchema : JsonObject) : Prop :=
  (∀ e ∈ inputSchema.entries, e.1 ≠ "x-mcp-header") ∧
    offChainInSchema true inputSchema = false ∧
    (∀ a ∈ annotations inputSchema, ∃ h, a.header = .String h ∧ h ≠ "" ∧
      h.toList.all isTchar = true ∧ ∃ t ∈ primitiveTypes, schemaType a.schema = some t) ∧
    ((annotations inputSchema).map lowerHeader).Nodup

/-- **Premise (J) of PA01: the path texts fit** (Lean only): the path text of every annotation has
at most `isize::MAX` bytes (`Defs.Sampling.MessageFits`; `ExtModel.growString` in the model of
`prim::join_dot`). Sufficient: only the annotations up to the first faulty one are joined. Every
Rust value meets it. -/
def PathTextsFit (inputSchema : JsonObject) : Prop :=
  ∀ a ∈ annotations inputSchema, MessageFits (pathText a.path)

/-- **Premise (M) of PA01: the message fits** (Lean only): the message of the first faulty
annotation, if any, has at most `isize::MAX` bytes (`ExtModel.growString` in the models of the five
message functions of `prim`). Exact for the message. Every Rust value meets it. -/
def FaultFits (inputSchema : JsonObject) : Prop :=
  ∀ e, firstAnnotationFault [] (annotations inputSchema) = some e → MessageFits e

end Defs.ParamHeaders
