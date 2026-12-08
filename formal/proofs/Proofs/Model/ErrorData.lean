/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.External.WP

@[expose] public section

/-!
# Spec theorem for `ErrorData::unsupported_protocol_version` (`model.rs`, HS05)

HS05 `ErrorData::unsupported_protocol_version` (`model.rs` upstream lines 691–704; patched lines
707–718 and the `prim` function of hunk J1 of patch 22). It is called by HS04
`negotiate_protocol_version` (patched `service/server.rs` line 489), so it is intermediate and
restated in `formal/proofs/Proofs/Internal/Model.lean`.

Statements as signed off by the spec owner (Hoang Le Truong) on 2026-12-08, with their signed-off
theorem docstrings, copied from the draft byte for byte (checked mechanically, comments stripped and
whitespace normalised). Line citations: upstream `7caec76` unless marked "patched" (the copy with
translation patches 01–22).

Proved by unfolding the translated body; the data is the opaque
`ExtModel.unsupportedProtocolVersionData` (no-content rule, HSD3).
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

/-! ## HS05: `ErrorData::unsupported_protocol_version` (`model.rs` lines 691–704) -/

namespace rmcp.model.ErrorData

/-- **Spec theorem for `rmcp::model::ErrorData::unsupported_protocol_version`** (HS05)

Exactly the error with code `UNSUPPORTED_PROTOCOL_VERSION` (`-32022`, `model.rs` line 636), the
borrowed message `"Unsupported protocol version"` and the data
`Some(ExtModel.unsupportedProtocolVersionData requested supported)` (lines 692–704; patched lines
707–718 and the `prim` function of hunk J1, patched lines 3802–3810), the opaque value of the
`json!` object `{"requested": requested, "supported": supported}` (no-content rule, HSD3: nothing
is stated about its fields). No premise; no failure (the `json!` of version strings does not fail).

Recorded behaviour HSR6 (Rust evidence only, the data is opaque): the data echoes the requested
version string verbatim (patch-02 test `hs_unsupported_protocol_version`: `"x \"y\""` is
serialized as `"requested":"x \"y\""`). Through HS04 the requested version is the client's
`protocolVersion`, an arbitrary string. Agent-safety note: a gateway or host that shows JSON-RPC
error data to an LLM shows a client-chosen string, labelled as server data; it is not a server
statement. Placement: internal (intermediate: called by HS04, patched line 489). Restated as
`Theorems.model.ErrorData.unsupported_protocol_version`. -/
@[step]
theorem unsupported_protocol_version_spec (requested : model.ProtocolVersion)
    (supported : Slice model.ProtocolVersion) :
    unsupported_protocol_version requested supported ⦃ (result : model.ErrorData) =>
      result =
        { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
          message := .Borrowed (toStr "Unsupported protocol version"),
          data := some (ExtModel.unsupportedProtocolVersionData requested supported.val) } ⦄ := by
  simp only [unsupported_protocol_version, model.prim.unsupported_protocol_version_data,
    model.ErrorData.new, core.convert.IntoFrom.into,
    alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from, bind_ok, WP.spec_ok]

end rmcp.model.ErrorData
