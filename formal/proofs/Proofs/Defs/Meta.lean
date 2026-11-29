/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Defs.Bytes

@[expose] public section

/-!
# Definitions used only by the internal `meta.rs` statements

Signed off by the spec owner (Hoang Le Truong) on 2026-11-29 (decision YS1) together with the
statements; drafted by AI (Claude Code, `claude-opus-5-5`) for the specification stage of the
`_meta` helpers (Y01–Y27).

The definitions of `Defs.Meta` that only internal statements use (decision XS3, 2026-11-28; human
decision 2026-11-24 on `proofs/Proofs/Defs/`): the decoding of a stored protocol version, read by
the intermediate Y14 `RequestMetaObject::protocol_version` (its statements and compositions are in
`formal/proofs/Proofs/Internal/Model/Meta.lean`). The definitions of the public statements are in
`formal/specs/Defs/Meta.lean`, in the same Lean namespace.

**Line citations.** `model.rs` lines are upstream `crates/rmcp/src/model.rs` at origin/main
`7caec76`.
-/

namespace Defs.Meta

open Aeneas.Std
open Defs (utf8Bytes)
open rmcp

/-- The five protocol versions that `ProtocolVersion::deserialize` maps to their constants
(`model.rs` lines 289–293; constants lines 169–173). **Internal-only** (used only by the
intermediate Y14 through `ProtocolVersionDecodes`; decision XS3). -/
def knownVersions : List String :=
  ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"]

/-- **`r` is the decoding of `v` as a `ProtocolVersion`** (`ProtocolVersion::deserialize(v).ok()`,
`model.rs` lines 281–298: a `String` is deserialized first, which from a `&Value` accepts only a
JSON string (`serde_json` `value/de.rs` lines 918–933); a known version gives its constant, a
`Cow::Borrowed` of the literal; any other string, including `""`, gives `Cow::Owned` of it; every
other value is an error, `none`). It determines `r`. Written from the cited sources, not copied
from the trusted model of `prim::decode_protocol_version`. **Internal-only** (used only by the
intermediate Y14 and its compositions; decision XS3). -/
def ProtocolVersionDecodes (v : serde_json.value.Value) (r : Option model.ProtocolVersion) :
    Prop :=
  match v with
  | .String s =>
    if s ∈ knownVersions then ∃ b : Str, b.val = utf8Bytes s ∧ r = some (.Borrowed b)
    else r = some (.Owned s)
  | _ => r = none

end Defs.Meta
