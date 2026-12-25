/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal
public import Defs.Bytes
public import Defs.IntParse
public import Defs.Skill
public import Proofs.Defs.MetadataResolver
public import Proofs.Defs.Text

@[expose] public section

/-!
# Definitions for the internal skill-catalog statements (SC01–SC08, SCC1–SCC5)

The 32 definitions of the statements about `directory_child` (SC08), `check_walked` (SC07),
`is_manifest` (SC06), `parent` (SC01), `file_name` (SC02), `uri_of` (SC03), `is_textual` (SC04) and
`mime_type_of` (SC05) of `crates/rmcp/src/handler/server/skill_catalog.rs` and their companions
SCC1–SCC5. Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-24; signed off by
the spec owner (Hoang Le Truong) on 2026-12-25 with the statements (decision SCD14) as the
definitions section of the draft `formal/specs/Drafts/SkillCatalog.lean` at `04ec0ca`, from which
the definitions and their docstrings are copied byte for byte (checked mechanically). Used only by
internal statements, proved in `formal/proofs/Proofs/Handler/Server/SkillCatalog.lean` and restated
in `formal/proofs/Proofs/Internal/Handler/Server/SkillCatalog.lean`, hence a `Proofs` module (human
decision 2026-11-24), Lean namespace `Defs.SkillCatalog`. A bare line number is a line of
`skill_catalog.rs` at upstream `7caec76`; O1–O15 are the observations of
`formal/trusted/evidence/README.md`, "Observations for the owner (patch 29)".

Reused, not copied: `Defs.utf8Bytes` (`specs/Defs/Bytes.lean`); from `Defs.Skill`
(`specs/Defs/Skill.lean`, signed off with K01–K20): `asciiByte`, `lastSegment` (the last
`/`-separated segment), `skillMd` (`SKILL.md`), `isUnreserved` (RFC 3986 unreserved bytes),
`upperHexDigit`, `decodePercent` (RFC 3986 percent-decoding) and `UsizeFits`;
`Defs.IntParse.isAsciiDigit`; `Defs.Sampling.MessageFits` (a text of at most `isize::MAX` bytes);
`Defs.MetadataResolver.asciiToLower` (`u8::to_ascii_lowercase`, N11); `Defs.Text.textOf` (the Lean
`String` of UTF-8 bytes, TRD16). Written from the Rust source and the documentation of the std
functions it calls; `lookupFile` restates the model of `HashMap::get` (the first entry with an
equal key), as F03 does (human decision SCD11). Trusted names used (`formal/trusted/Rmcp/`):
`ExtModel.maxStringBytes` (`isize::MAX`) in `SkillUriFits`; the model types
`std.collections.hash.map.HashMap` (its field `entries`; `CatalogFiles`, `lookupFile`) and
`std.hash.random.RandomState` (a type parameter of `CatalogFiles`), and `alloc.rcs.arc.Arc` (its
field `data`; `servedSize`). -/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.SkillCatalog

open Defs (utf8Bytes)
open Defs.Skill (asciiByte lastSegment skillMd isUnreserved upperHexDigit)
open Defs.IntParse (isAsciiDigit)
open Defs.MetadataResolver (asciiToLower)
open Defs.Text (textOf)
open rmcp.handler.server.skill_catalog (Entry CatalogFile)

/-! ### SC01, SC02: parent and file name -/

/-- **The split of a walked path at its last `/`** (SC01 `parent` and SC02 `file_name`, lines
710–716: `path.rsplit_once('/')`, then `map_or("", |(parent, _)| parent)` and
`map_or(path, |(_, name)| name)`): the pair of the bytes before the last `/` and the bytes after
it; for a path without `/`, the empty parent and the whole path. Written on the `/`-separated
components (Lean's `List.splitOn`, empty components kept): the file name is the last component
(`Defs.Skill.lastSegment`, the same split) and the parent the other components joined again with
`/`. Only the byte 0x2F separates (O1): `a//b` gives (`a/`, `b`), `a/` gives (`a`, the empty
text), `/` gives (the empty text, the empty text). -/
def splitAtLastSlash (path : List U8) : List U8 × List U8 :=
  ([asciiByte '/'].intercalate (path.splitOn (asciiByte '/')).dropLast, lastSegment path)

/-! ### SC03: the URI of a path -/

/-- **A byte that `uri_of` keeps** (line 721:
`byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.' | b'_' | b'~' | b'/')`): an ASCII
letter or digit, `-`, `.`, `_` or `~` (the unreserved bytes of RFC 3986 section 2.3,
`Defs.Skill.isUnreserved`) or `/`. -/
def isUriPathByte (b : U8) : Bool :=
  isUnreserved b || decide (b = asciiByte '/')

/-- **The percent-encoding of a path** (lines 720–726): each byte in order, a kept byte
(`isUriPathByte`) as it is (`uri.push(byte as char)`, line 722; a kept byte is ASCII, so the
character is that one byte), every other byte as `%` and its two upper-case hexadecimal digits
(`uri.push_str(&format!("%{byte:02X}"))`, line 724; `{:02X}` writes the digits `0`–`9`, `A`–`F`,
padded with `0` to two). Each byte of a multi-byte UTF-8 character is written on its own, `%`
itself becomes `%25`, and `.`, `..` and repeated `/` are kept (O2). -/
def encodePath (path : List U8) : List U8 :=
  path.flatMap fun b =>
    if isUriPathByte b then [b]
    else [asciiByte '%', upperHexDigit (b.val / 16), upperHexDigit (b.val % 16)]

/-- **The scheme of a skill URI**, `skill://` (`URI_SCHEME`, line 118; `String::from(URI_SCHEME)`,
line 719), as bytes. -/
def uriScheme : List U8 := utf8Bytes "skill://"

/-- **The URI of a walked path** (SC03 `uri_of`, lines 718–728): `skill://` followed by the
percent-encoding of the path (`encodePath`). -/
def skillUri (path : List U8) : List U8 := uriScheme ++ encodePath path

/-- **The URI fits in a `String`** (premise of SC03 and SC08): `skillUri path` has at most
`isize::MAX` bytes (`ExtModel.maxStringBytes`), the length above which `String::push` and
`String::push_str` panic with "capacity overflow" (`alloc/src/raw_vec/mod.rs`, `layout_array`, as
modelled by `ExtModel.growString`). Every path held in memory meets it: the URI has at most
`8 + 3 * n` bytes for `n` path bytes, and the address space of the translated target has at most
`2^57` bytes. -/
def SkillUriFits (path : List U8) : Prop := (skillUri path).length ≤ ExtModel.maxStringBytes

/-- **An upper-case hexadecimal digit**, `0`–`9` or `A`–`F` (the digits `{:02X}` writes). -/
def isUpperHexDigit (b : U8) : Bool :=
  isAsciiDigit b || (65 ≤ b.val && b.val ≤ 70)

/-- **A well-formed percent-encoded path text** (SCC3): split at the `%` bytes, the first part has
only kept bytes (`isUriPathByte`), and every later part starts with two upper-case hexadecimal
digits followed by kept bytes only. So every byte is a kept byte or belongs to an escape `%XX` with
upper-case digits, and every `%` starts such an escape. Written on the parts between the `%` bytes,
as `Defs.Skill.decodePercent` is. The arm `[] => true` is never taken: `List.splitOn` never
returns the empty list. -/
def isEncodedPath (text : List U8) : Bool :=
  match text.splitOn (asciiByte '%') with
  | [] => true
  | first :: parts =>
    first.all isUriPathByte && parts.all fun part =>
      match part with
      | h :: l :: rest => isUpperHexDigit h && isUpperHexDigit l && rest.all isUriPathByte
      | _ => false

/-! ### SC04: textual MIME types -/

/-- **The six MIME types `is_textual` accepts besides the `text/` ones** (lines 733–741, the
`matches!` on six string literals), in the Rust order. A restatement of the Rust table. -/
def textualMimeTypes : List String :=
  ["application/json", "application/xml", "application/yaml", "application/toml",
    "application/x-sh", "image/svg+xml"]

/-- **A textual MIME type** (SC04 `is_textual`, lines 731–742): the bytes start with `text/`
(`mime_type.starts_with("text/")`, line 732; `text/` itself included) or equal one of
`textualMimeTypes` byte for byte. Case-sensitive, no parameter or white space removed (O6). Apart
from the byte-wise comparison it restates the Rust table. -/
def isTextualMimeType (mimeType : List U8) : Bool :=
  decide (utf8Bytes "text/" <+: mimeType) ||
    textualMimeTypes.any fun t => decide (utf8Bytes t = mimeType)

/-! ### SC05: the MIME type of a path -/

/-- **The extension of a path** (SC05, lines 746–747: `file_name(path).rsplit_once('.')`, the
second part): the bytes after the last `.` of the file name (`Defs.Skill.lastSegment`, SC02), `none`
when the file name has no `.`. A `.` in a directory name is not used; a file name that starts with
`.`, such as `.md`, has an extension (O5). -/
def extensionOf (path : List U8) : Option (List U8) :=
  if asciiByte '.' ∈ lastSegment path then
    some (((lastSegment path).splitOn (asciiByte '.')).getLastD [])
  else none

/-- **The lowered extension** (line 748: `extension.to_ascii_lowercase()`): the extension with the
ASCII letters `A`–`Z` lowered (`Defs.MetadataResolver.asciiToLower`, `u8::to_ascii_lowercase`);
every other byte is kept, so non-ASCII letters (fullwidth letters, the Kelvin sign) are not folded
(O5). -/
def lowerExtension (path : List U8) : Option (List U8) :=
  (extensionOf path).map (·.map asciiToLower)

/-- **The table of `mime_type_of`** (lines 750–770): the 26 pairs of an extension literal and its
MIME type, in the Rust order (the 21 arms, an arm with two literals giving two rows;
`MARKDOWN_MIME_TYPE` is `text/markdown`, line 119). A restatement of the Rust table, row for
row. -/
def mimeTable : List (String × String) :=
  [("md", "text/markdown"), ("markdown", "text/markdown"), ("txt", "text/plain"),
    ("html", "text/html"), ("htm", "text/html"), ("css", "text/css"), ("csv", "text/csv"),
    ("xml", "application/xml"), ("json", "application/json"), ("yaml", "application/yaml"),
    ("yml", "application/yaml"), ("toml", "application/toml"), ("js", "text/javascript"),
    ("mjs", "text/javascript"), ("ts", "text/x-typescript"), ("py", "text/x-python"),
    ("rs", "text/x-rust"), ("sh", "application/x-sh"), ("png", "image/png"),
    ("jpg", "image/jpeg"), ("jpeg", "image/jpeg"), ("gif", "image/gif"),
    ("svg", "image/svg+xml"), ("webp", "image/webp"), ("pdf", "application/pdf"),
    ("zip", "application/zip")]

/-- **The MIME type of an extension** (lines 749–773: `match extension.as_deref()`, the string
patterns compared byte for byte): the MIME type of the row of `mimeTable` whose extension equals
the bytes, `none` if there is none (`_ => return None`, line 771). The extensions of the table are
pairwise distinct, so the row is unique. A restatement of the Rust table. -/
def mimeTypeOfExtension (extension : List U8) : Option (List U8) :=
  (mimeTable.find? fun row => decide (utf8Bytes row.1 = extension)).map fun row => utf8Bytes row.2

/-! ### SC06: manifests -/

/-- **A manifest entry** (SC06 `is_manifest`, lines 706–708): the kind is not `Directory` (also an
`Unsupported` entry) and the file name of the path (`Defs.Skill.lastSegment`, SC02) is `SKILL.md`
byte for byte (`SKILL_MD`, `model/skill.rs` line 323; `Defs.Skill.skillMd`). Case-sensitive (O7). -/
def isManifestEntry (entry : Entry) : Bool :=
  match entry.kind with
  | .Directory => false
  | _ => decide (lastSegment (utf8Bytes entry.path) = skillMd)

/-! ### SC07: the checks of a walked skill -/

/-- Whether an entry has the kind `Unsupported` (`entry.kind == Kind::Unsupported`, line 421; the
derived `PartialEq` of `Kind`, line 271). -/
def isUnsupported (entry : Entry) : Bool :=
  match entry.kind with
  | .Unsupported => true
  | _ => false

/-- Whether an entry has the kind `File` (`entry.kind == Kind::File`, line 427). -/
def isFile (entry : Entry) : Bool :=
  match entry.kind with
  | .File => true
  | _ => false

/-- **The first `Unsupported` entry** (line 421:
`entries.iter().find(|entry| entry.kind == Kind::Unsupported)`), in the order of the slice; `none`
if there is none. -/
def firstUnsupported (entries : List Entry) : Option Entry :=
  entries.find? isUnsupported

/-- **The number of `File` entries** (lines 427 and 429: `files.clone().count()` of the filter);
directories and `Unsupported` entries are not counted (O8). -/
def fileCount (entries : List Entry) : Nat :=
  (entries.filter isFile).length

/-- **The sum of the sizes of the `File` entries** (lines 427 and 430:
`files.map(|entry| entry.size).sum::<u64>()`), as a natural number (the `u64` sum is this number
when it is at most `u64::MAX`, the premise `h_sum` of SC07; O9). The sizes are those the entries
carry, not checked against anything (O8). -/
def fileBytes (entries : List Entry) : Nat :=
  ((entries.filter isFile).map fun entry => entry.size.val).sum

/-- **The file limit**, `SKILL_FILE_LIMIT` (line 113): 512. -/
def skillFileLimit : Nat := 512

/-- **The byte limit**, `SKILL_BYTE_LIMIT` (line 116): `16 * 1024 * 1024` = 16777216. -/
def skillByteLimit : Nat := 16 * 1024 * 1024

/-- **The unsupported message** (lines 422–425:
`format!("{} is unavailable, is a symlink or special file, or has a non-UTF-8 name", entry.path)`):
the path as it is (the `Display` of `str`), then the literal text. -/
def unsupportedMessage (path : String) : String :=
  path ++ " is unavailable, is a symlink or special file, or has a non-UTF-8 name"

/-- **The limit message** (lines 433–436: a `format!` of the string literal
`"{files} files and {bytes} bytes exceed the limit of {SKILL_FILE_LIMIT} files or \` and
`{SKILL_BYTE_LIMIT} bytes, so hosts need not load it"`, the `\` joining its two lines): the count
and the sum in decimal without padding (`Nat.repr`; the `Display` of `usize` and `u64`), and the two
limits in decimal, `512` and `16777216` (`skillFileLimit`, `skillByteLimit`). -/
def overLimitMessage (files bytes : Nat) : String :=
  toString files ++ " files and " ++ toString bytes ++
    " bytes exceed the limit of 512 files or 16777216 bytes, so hosts need not load it"

/-- **The result of SC07 for the entries** (lines 420–439), in the Rust order: the unsupported
message of the first `Unsupported` entry (lines 421–426), before anything is counted or summed;
otherwise the limit message with the count and the sum when the count is above 512 or the sum
above 16777216 (lines 432–437; both limits inclusive, O8); otherwise `Ok(())` (line 438). -/
def walkCheck (entries : List Entry) : core.result.Result Unit String :=
  match firstUnsupported entries with
  | some entry => .Err (unsupportedMessage entry.path)
  | none =>
    if skillFileLimit < fileCount entries ∨ skillByteLimit < fileBytes entries then
      .Err (overLimitMessage (fileCount entries) (fileBytes entries))
    else .Ok ()

/-! ### SC08: directory listings -/

/-- The type of the `files` map of a snapshot (`HashMap<String, CatalogFile>`: the field `files` of
`Snapshot`, line 261, and the parameter of `directory_child`, line 404), as the model type
`std.collections.hash.map.HashMap`. -/
abbrev CatalogFiles : Type :=
  std.collections.hash.map.HashMap String CatalogFile std.hash.random.RandomState
    alloc.alloc.Global

/-- **The file stored under a URI** (line 410: `files.get(&uri)`): the value of the first entry of
the map whose key equals the URI, `none` if no key does; the model of `HashMap::get` with `String`
keys. For a map whose keys are pairwise distinct, as every Rust map's are, it is the value stored
under the URI, whatever the order of the entries. -/
def lookupFile (files : CatalogFiles) (uri : String) : Option CatalogFile :=
  (files.entries.find? fun e => decide (e.1 = uri)).map Prod.snd

/-- **The URI of an entry** (line 405: `uri_of(&entry.path)`), as a Lean `String`: the text of
`skillUri` of the bytes of the path (ASCII bytes, so `Defs.Text.textOf` gives the text with exactly
these bytes). -/
def entryUri (entry : Entry) : String :=
  textOf (skillUri (utf8Bytes entry.path))

/-- **The name of an entry** (line 406: `file_name(&entry.path)`, converted by `Resource::new`,
`model/resource.rs` line 44), as a Lean `String`: the text of the bytes after the last `/` of the
path (`Defs.Skill.lastSegment`; a part of a UTF-8 text cut at an ASCII byte is UTF-8). -/
def entryName (entry : Entry) : String :=
  textOf (lastSegment (utf8Bytes entry.path))

/-- **A catalog resource** (`Resource::new(uri, name)`, `model/resource.rs` lines 41–53, with the
MIME type and the size set): the URI and the name given, the MIME type and the size given, and
`title`, `description`, `icons`, `meta` and `annotations` `None`. -/
def catalogResource (uri «name» : String) (mimeType : Option String) (size : Option U64) :
    model.resource.Resource :=
  { uri, «name», title := none, description := none, mime_type := mimeType, size,
    icons := none, «meta» := none, annotations := none }

/-- **The size a file is listed with** (line 411: `file.bytes.len() as u64`): the number of bytes
held in the snapshot, as a `u64` (exact: a slice has at most `usize::MAX` bytes, which is at most
`u64::MAX`), not the size the walk recorded (O11). -/
def servedSize (file : CatalogFile) : U64 :=
  ⟨BitVec.ofNat _ file.bytes.data.val.length⟩

/-- **The result of SC08** (lines 404–417), by the kind of the entry: a `Directory` gives the
resource with its URI (SC03) and name (SC02), the MIME type `inode/directory`
(`DIRECTORY_MIME_TYPE`, `model/skill.rs` line 24; `with_mime_type`, `model/resource.rs` lines 65–68)
and no size (line 408); a `File` gives `none` when its URI is not a key of `files` (the `?` of line
410), otherwise the resource with its URI and name, the MIME text stored for the file copied as it
is (`None` stays `None`; line 412) and the size `servedSize` (line 411); an `Unsupported` entry
gives `none` (line 415). The size recorded in the entry is not used (O11). -/
def directoryChild (entry : Entry) (files : CatalogFiles) : Option model.resource.Resource :=
  match entry.kind with
  | .Directory =>
    some (catalogResource (entryUri entry) (entryName entry) (some "inode/directory") none)
  | .File =>
    (lookupFile files (entryUri entry)).map fun file =>
      catalogResource (entryUri entry) (entryName entry) (file.mime_type.map fun m => textOf m.val)
        (some (servedSize file))
  | .Unsupported => none

end Defs.SkillCatalog
