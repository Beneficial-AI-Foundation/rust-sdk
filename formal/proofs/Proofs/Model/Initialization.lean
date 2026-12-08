/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs
public import Proofs.External.WP
public import Proofs.External.String
public import Proofs.External.Meta
public import Proofs.External.Skill
public import Proofs.External.Std
public import Proofs.Model.Skill.Verify
public import Proofs.Model.Meta.Common

@[expose] public section

/-!
# Spec theorems for the initialization and discovery API of `model.rs` (I01–I35)

The `pub` functions of `model.rs` that set up a session: `ProtocolVersion` (I01 `Default`, I02
`as_str`, I03 `has_initialize`, I04 `known_up_to`), `InitializeRequestParams` (I05 `new`, I06
`with_protocol_version`, I24 `Default`), `InitializeResult` (I07 `new`, I08 `with_instructions`, I09
`with_server_info`, I10 `with_protocol_version`, I23 `Default`), `ServerPeerInfo` (I11 `new`, I12
`with_server_info`, I13 `with_instructions`, I14 `From<InitializeResult>`, I22
`from_discover_result`), `DiscoverResult` (I15 `new`, I16 `server_info`, I17 `set_server_info`, I18
`with_server_info`, I19 `from_server_info`, I20 `with_ttl_ms`, I21 `with_cache_scope`), `Icon` (I25
`new`, I26 `with_mime_type`, I27 `with_sizes`, I28 `with_theme`) and `Implementation` (I29
`Default`, I30 `new`, I31 `from_build_env`, I32 `with_title`, I33 `with_description`, I34
`with_icons`, I35 `with_website_url`); the helpers I04a `count_known_up_to` and I04b `known_at_most`
(patch-only, hunk K1 of translation patch 17) and the private I16a `server_info_from_meta` and I17a
`set_server_info_on_meta` (hunks D1, D2 move their serde calls into `model::prim`); the failure
companions, the corollaries under "every key fits" and ten compositions. Statements as signed off on
2026-12-02 (decision IS1). The 47 top-level statements are restated in
`formal/specs/Specs/Model.lean`, the 20 about intermediate, private or patch-only functions, or
mentioning them, in `formal/proofs/Proofs/Internal/Model.lean` (52 and 15 when signed off; one
composition moved by decision MHD9a, the four statements of I03 by decision HSS2). The theorem
docstrings below are the signed-off text, with the bug numbers of decision IS2 added (IR3: bug H48,
IR4: bug H49; IR10, bug H50, concerns `negotiate_protocol_version`, covered since 2026-12-08 by HS04
of the `handler/server` cycle, `formal/proofs/Proofs/Internal/Service/Server.lean`).

Proved by unfolding the translated bodies with the external models, through the rewrite lemmas of
namespace `Proofs.Model.Initialization` below. The constants: `known_versions_val` (the five
borrowed literals of `KNOWN_VERSIONS`) and `map_versionBytes_known_versions` (their texts are
`knownTexts`). The text order: `Proofs.External.Meta.le_str_eq` (`<&str as PartialOrd>::le` is the
negation of `ExtModel.bytesLt` in the other direction) with `decide_le_eq_not_bytesLt` (that is
the byte order `≤`), and `Proofs.External.Meta.lt_str_eq` with
`Proofs.Model.Skill.bytesLt_eq_true_iff_lt` for `<`. The loop of I04a by induction on the
remaining count (`count_known_up_to_loop_val`, one iteration unfolded by
`count_known_up_to_loop_eq`); its count is the `take_while` prefix of the known texts `≤ max`,
which is their filter because the texts are strictly ascending
(`filter_knownTexts_eq_takeWhile`, the four comparisons by `decide +kernel`). The `_meta` readers
I16a, I16, I22 through the lookup lemmas
`Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile` and `find_borrowStr_eq_fail_of_takeWhile`
(`Proofs/External/Std.lean`), the byte comparison turned into string equality by
`Proofs.External.Utf8.utf8_injective`; the writers I17a, I17, I18, I19 through
`Proofs.Model.Meta.inserted_mapInsert`. The compositions rewrite the calls with the same lemmas
(the written map keeps `KeysFit` by `keysFit_mapInsert_server_info`; a successful call has a
fitting version by `versionFits_of_eq_ok`); the concrete vectors (I03 on the five known versions,
I04 at each known version) by `decide +kernel`.

Source: "crates/rmcp/src/model.rs", upstream `7caec76`: I01–I04 lines 156–269, I05–I14
lines 1250–1438, I15–I22 and the helpers I16a, I17a lines 1497–1587, I23, I24 lines 1592–1612,
I25–I35 lines 1657–1754. I04 (patched lines 265–268), I04a (patched 274–280) and I04b (patched
282–284) through hunk K1, I16a (patched 1516–1519) through hunk D1 and I17a (patched 1521–1524)
through hunk D2 of translation patch 17, with the functions `prim::implementation_from_value` and
`prim::implementation_to_value` at patched lines 3713–3719 (patched copy
`.llbc/work/crates/rmcp/src/model.rs`); linkage `patch-17` for I04, I16–I19 and I22 (which reach
the changed code), `ORIGINAL` for I01–I03, I05–I15, I20, I21 and I23–I35.
The per-function lines in the theorem docstrings are upstream lines unless marked "patched". Bugs
H48, H49, H50 (low), the recorded behaviours IR1, IR2, IR5–IR9, premises and external models: see
`formal/specs/Specs/Model.lean`, "Initialization and discovery API (I01–I35)".
-/

open Aeneas Aeneas.Std Result
open Defs (utf8Bytes)
open Defs.Skill (mapLookup UsizeFits)
open Defs.Meta (versionBytes VersionFits KeysFit Inserted)
open rmcp

namespace Proofs.Model.Initialization

open rmcp ExtModel
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits KeysFit)

/-- The five known version texts, oldest first. -/
def knownTexts : List String :=
  ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"]

theorem V_2024_11_05_eq :
    model.ProtocolVersion.V_2024_11_05 = .Borrowed (toStr "2024-11-05") := by
  unfold model.ProtocolVersion.V_2024_11_05; rfl
theorem V_2025_03_26_eq :
    model.ProtocolVersion.V_2025_03_26 = .Borrowed (toStr "2025-03-26") := by
  unfold model.ProtocolVersion.V_2025_03_26; rfl
theorem V_2025_06_18_eq :
    model.ProtocolVersion.V_2025_06_18 = .Borrowed (toStr "2025-06-18") := by
  unfold model.ProtocolVersion.V_2025_06_18; rfl
theorem V_2025_11_25_eq :
    model.ProtocolVersion.V_2025_11_25 = .Borrowed (toStr "2025-11-25") := by
  unfold model.ProtocolVersion.V_2025_11_25; rfl

/-- `KNOWN_VERSIONS` lists the five borrowed constants. -/
theorem known_versions_val : model.ProtocolVersion.KNOWN_VERSIONS.val =
    [.Borrowed (toStr "2024-11-05"), .Borrowed (toStr "2025-03-26"),
      .Borrowed (toStr "2025-06-18"), .Borrowed (toStr "2025-11-25"),
      .Borrowed (toStr "2026-07-28")] := by
  unfold model.ProtocolVersion.KNOWN_VERSIONS
  rw [V_2024_11_05_eq, V_2025_03_26_eq, V_2025_06_18_eq, V_2025_11_25_eq,
    Proofs.Model.Meta.V_2026_07_28_eq]
  rfl

theorem known_versions_length : model.ProtocolVersion.KNOWN_VERSIONS.val.length = 5 := by
  rw [known_versions_val]; rfl

/-- The texts of `KNOWN_VERSIONS` are `knownTexts`. -/
theorem map_versionBytes_known_versions :
    model.ProtocolVersion.KNOWN_VERSIONS.val.map versionBytes = knownTexts.map utf8Bytes := by
  simp only [known_versions_val, knownTexts, List.map_cons, List.map_nil, versionBytes,
    Proofs.External.Utf8.toStr_val, Proofs.External.Utf8.utf8Bytes_eq_utf8]

/-- Every entry of `KNOWN_VERSIONS` is borrowed. -/
theorem versionFits_of_mem_known_versions (v : model.ProtocolVersion)
    (h : v ∈ model.ProtocolVersion.KNOWN_VERSIONS.val) : VersionFits v := by
  rw [known_versions_val] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact Proofs.Model.Meta.versionFits_borrowed _

/-- The byte order `≤` is the negation of `bytesLt` in the other direction (with
`Proofs.External.Meta.le_str_eq`, `<&str as PartialOrd>::le` is the byte order `≤`). -/
theorem decide_le_eq_not_bytesLt (a b : List U8) : decide (a ≤ b) = !bytesLt b a := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', ← not_lt,
    ← Proofs.Model.Skill.bytesLt_eq_true_iff_lt, Bool.not_eq_true]

/-- The bytes of `SERVER_INFO_META_KEY`. -/
theorem SERVER_INFO_META_KEY_val :
    model.SERVER_INFO_META_KEY.val = utf8 "io.modelcontextprotocol/serverInfo" := by
  unfold model.SERVER_INFO_META_KEY; exact Proofs.External.Utf8.toStr_val _ _

/-- `Implementation::from_build_env` is `rmcp 3.10.0`. -/
theorem from_build_env_eq : model.Implementation.from_build_env =
    ok
      { «name» := "rmcp", title := none, version := "3.10.0", description := none,
        icons := none, website_url := none } := by
  simp only [model.Implementation.from_build_env,
    Proofs.Model.Meta.to_owned_eq_of_val_eq (Proofs.External.Utf8.toStr_val _ _), bind_ok]

/-- `set_server_info_on_meta` inserts the encoding under the key. -/
theorem set_server_info_on_meta_eq (m : model.meta.MetaObject) (info : model.Implementation) :
    model.set_server_info_on_meta m info =
      ok ⟨(mapInsert "io.modelcontextprotocol/serverInfo" (encodeImplementation info)
        m.entries).2⟩ := by
  simp only [model.set_server_info_on_meta, model.prim.implementation_to_value,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMutMapStringValue.deref_mut,
    Proofs.Model.Meta.to_owned_eq_of_val_eq SERVER_INFO_META_KEY_val,
    serde_json.map.MapStringValue.insert, bind_ok, uncurry_apply_pair]

/-- `DiscoverResult::set_server_info` stores the encoding into the meta (empty if absent). -/
theorem set_server_info_eq (self : model.DiscoverResult) (info : model.Implementation) :
    model.DiscoverResult.set_server_info self info =
      ok { self with «meta» := some ⟨(mapInsert "io.modelcontextprotocol/serverInfo"
        (encodeImplementation info) (self.meta.getD ⟨[]⟩).entries).2⟩ } := by
  unfold model.DiscoverResult.set_server_info
  cases h : self.meta with
  | none =>
    simp only [core.option.Option.get_or_insert_default,
      model.meta.MetaObject.Insts.CoreDefaultDefault.default,
      serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default, bind_ok,
      set_server_info_on_meta_eq, Option.getD_none, uncurry_apply_pair]
  | some old =>
    simp only [core.option.Option.get_or_insert_default, bind_ok, set_server_info_on_meta_eq,
      Option.getD_some, uncurry_apply_pair]

/-- Setting the server-information key keeps `KeysFit` of the meta (the empty map if absent):
the key itself fits. -/
theorem keysFit_mapInsert_server_info (o : Option model.meta.MetaObject)
    (v : serde_json.value.Value) (h : ∀ m, o = some m → KeysFit m) :
    KeysFit (⟨(mapInsert "io.modelcontextprotocol/serverInfo" v (o.getD ⟨[]⟩).entries).2⟩ :
      model.meta.MetaObject) := by
  refine Proofs.Model.Meta.keysFit_mapInsert _ _ v
    (Proofs.Model.Meta.usizeFits_of_val_eq SERVER_INFO_META_KEY_val) ?_
  cases hm : o with
  | none => exact Proofs.Model.Meta.keysFit_nil
  | some old => exact h old hm

/-- Comparing a key's bytes with those of `SERVER_INFO_META_KEY` is comparing the strings. -/
theorem decide_utf8_eq_server_info_key (k : String) :
    decide (utf8 k = model.SERVER_INFO_META_KEY.val) =
      decide (k = "io.modelcontextprotocol/serverInfo") := by
  rw [SERVER_INFO_META_KEY_val]
  exact decide_eq_decide.2 ⟨Proofs.External.Utf8.utf8_injective, congrArg utf8⟩

/-- The `take_while` prefix of the model of `Map::get` at `SERVER_INFO_META_KEY`. -/
theorem takeWhile_server_info_key (m : model.meta.MetaObject) :
    m.entries.takeWhile (fun e => !decide (utf8 e.1 = model.SERVER_INFO_META_KEY.val)) =
      m.entries.takeWhile (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")) := by
  congr 1
  funext e
  rw [decide_utf8_eq_server_info_key]

/-- The lookup of the model of `Map::get` at `SERVER_INFO_META_KEY` is `mapLookup`. -/
theorem find?_server_info_key (m : model.meta.MetaObject) :
    (m.entries.find? (fun e => decide (utf8 e.1 = model.SERVER_INFO_META_KEY.val))).map
        Prod.snd = Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo" := by
  unfold Defs.Skill.mapLookup
  congr 2
  funext e
  rw [decide_utf8_eq_server_info_key, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]

/-- `server_info_from_meta` decodes the value under the key, when the keys borrowed before it
fit (the exact success condition of the model of `Map::get`). -/
theorem server_info_from_meta_eq_of_takeWhile (m : model.meta.MetaObject)
    (h : ∀ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), Defs.Skill.UsizeFits e.1) :
    model.server_info_from_meta m =
      ok ((Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo").bind
        decodeImplementationOwned) := by
  rw [← takeWhile_server_info_key] at h
  simp only [model.server_info_from_meta,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get,
    Proofs.External.HashMap.find_borrowStr_eq_of_takeWhile _ m.entries h, bind_ok,
    find?_server_info_key]
  cases Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo" <;> rfl

/-- `server_info_from_meta` fails when a key borrowed before the match is too long. -/
theorem server_info_from_meta_eq_fail (m : model.meta.MetaObject)
    (h : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")),
        ¬ Defs.Skill.UsizeFits e.1) :
    model.server_info_from_meta m = fail .maximumSizeExceeded := by
  obtain ⟨e, he, hbig⟩ := h
  rw [← takeWhile_server_info_key] at he
  simp only [model.server_info_from_meta,
    model.meta.MetaObject.Insts.CoreOpsDerefDerefMapStringValue.deref,
    serde_json.map.MapStringValue.get,
    Proofs.External.HashMap.find_borrowStr_eq_fail_of_takeWhile _ m.entries
      ⟨e, he, Nat.lt_of_not_le hbig⟩, bind_ok, bind_fail]

/-- `KeysFit` implies the `take_while` condition. -/
theorem takeWhile_fits_of_keysFit (m : model.meta.MetaObject) (h : KeysFit m) :
    ∀ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), Defs.Skill.UsizeFits e.1 :=
  fun e he => h e ((List.takeWhile_sublist _).subset he)

/-- `server_info_from_meta` decodes the value under the key. -/
theorem server_info_from_meta_eq (m : model.meta.MetaObject) (h : KeysFit m) :
    model.server_info_from_meta m =
      ok ((Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo").bind
        decodeImplementationOwned) :=
  server_info_from_meta_eq_of_takeWhile m (takeWhile_fits_of_keysFit m h)

/-- `DiscoverResult::server_info` decodes the value under the key of the meta, if any. -/
theorem server_info_eq_of_takeWhile (self : model.DiscoverResult)
    (h : ∀ m, self.meta = some m → ∀ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), Defs.Skill.UsizeFits e.1) :
    model.DiscoverResult.server_info self =
      ok ((self.meta.bind fun m =>
        Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo").bind
          decodeImplementationOwned) := by
  unfold model.DiscoverResult.server_info
  cases hm : self.meta with
  | none =>
    simp only [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      bind_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      Option.bind_none]
  | some m =>
    simp only [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      bind_ok, server_info_from_meta_eq_of_takeWhile m (h m hm), Option.bind_some]

/-- `DiscoverResult::server_info` decodes the value under the key of the meta, if any. -/
theorem server_info_eq (self : model.DiscoverResult)
    (h : ∀ m, self.meta = some m → KeysFit m) :
    model.DiscoverResult.server_info self =
      ok ((self.meta.bind fun m =>
        Defs.Skill.mapLookup m "io.modelcontextprotocol/serverInfo").bind
          decodeImplementationOwned) :=
  server_info_eq_of_takeWhile self fun m hm => takeWhile_fits_of_keysFit m (h m hm)

/-- `DiscoverResult::server_info` fails when a key borrowed before the match is too long. -/
theorem server_info_eq_fail (self : model.DiscoverResult) (m : model.meta.MetaObject)
    (hm : self.meta = some m)
    (h : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")),
        ¬ Defs.Skill.UsizeFits e.1) :
    model.DiscoverResult.server_info self = fail .maximumSizeExceeded := by
  unfold model.DiscoverResult.server_info
  simp only [hm, core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    bind_ok, server_info_from_meta_eq_fail m h]

/-- `as_str` of `NO_INITIALIZE` is the literal `"2026-07-28"`. -/
theorem as_str_no_initialize :
    model.ProtocolVersion.as_str model.ProtocolVersion.NO_INITIALIZE = ok (toStr "2026-07-28") := by
  unfold model.ProtocolVersion.NO_INITIALIZE
  rw [Proofs.Model.Meta.V_2026_07_28_eq]
  rfl

/-- `has_initialize` of a version that fits is the byte comparison with `"2026-07-28"`. -/
theorem has_initialize_eq (v : model.ProtocolVersion) (h : VersionFits v) :
    model.ProtocolVersion.has_initialize v =
      ok (decide (versionBytes v < utf8Bytes "2026-07-28")) := by
  obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok v h
  simp only [model.ProtocolVersion.has_initialize, hs, as_str_no_initialize, bind_ok,
    Proofs.External.Meta.lt_str_eq, Proofs.External.Utf8.toStr_val, hsv, ok.injEq]
  rw [Bool.eq_iff_iff, Proofs.Model.Skill.bytesLt_eq_true_iff_lt, decide_eq_true_iff]
  rfl

/-- The `index`-th entry of `KNOWN_VERSIONS` against `m`, through `knownTexts`. -/
theorem match_known_versions_eq (i : Nat) (m : List U8) :
    (match model.ProtocolVersion.KNOWN_VERSIONS.val[i]? with
      | some v => decide (versionBytes v ≤ m)
      | none => false) =
    (match knownTexts[i]? with
      | some t => decide (utf8Bytes t ≤ m)
      | none => false) := by
  have h := congrArg (·[i]?) map_versionBytes_known_versions
  simp only [List.getElem?_map] at h
  cases h1 : model.ProtocolVersion.KNOWN_VERSIONS.val[i]? <;>
    cases h2 : knownTexts[i]? <;>
      simp_all only [Option.map_none, Option.map_some, getElem?_eq_none_iff, not_lt,
        reduceCtorEq, Option.some.injEq]

/-- `known_at_most` never fails: the `index`-th known version, if any, is `≤ max`. -/
theorem known_at_most_eq (index : Usize) (max : Str) :
    model.ProtocolVersion.known_at_most index max =
      ok (match model.ProtocolVersion.KNOWN_VERSIONS.val[index.val]? with
        | some v => decide (versionBytes v ≤ max.val)
        | none => false) := by
  unfold model.ProtocolVersion.known_at_most
  by_cases hi : index.val < model.ProtocolVersion.KNOWN_VERSIONS.val.length
  · obtain ⟨v, hv, rfl⟩ := Proofs.External.WP.exists_ok_of_spec
      (Slice.index_usize_spec model.ProtocolVersion.KNOWN_VERSIONS index hi)
    obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok _
      (versionFits_of_mem_known_versions _ (List.getElem_mem hi))
    have hlt : index < Slice.len model.ProtocolVersion.KNOWN_VERSIONS := by
      rw [UScalar.lt_equiv, Slice.len_val]; exact hi
    simp only [hlt, ↓reduceIte, hv, hs, bind_ok, Proofs.External.Meta.le_str_eq, hsv,
      List.getElem?_eq_getElem hi, decide_le_eq_not_bytesLt]
  · have hlt : ¬ index < Slice.len model.ProtocolVersion.KNOWN_VERSIONS := by
      rw [UScalar.lt_equiv, Slice.len_val]; exact hi
    simp only [hlt, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- One iteration of the `count_known_up_to` loop. -/
theorem count_known_up_to_loop_eq (max : Str) (count : Usize) :
    model.ProtocolVersion.count_known_up_to_loop max count =
      (do
        let r ← model.ProtocolVersion.count_known_up_to_loop.body max count
        match r with
        | .done y => ok y
        | .cont c => model.ProtocolVersion.count_known_up_to_loop max c) := by
  conv_lhs => unfold model.ProtocolVersion.count_known_up_to_loop; rw [loop]
  congr 1
  funext r
  rcases r with c | y <;> rfl

/-- The `count_known_up_to` loop from `count` adds the length of the `take_while` prefix of
the remaining known texts `≤ max`. -/
theorem count_known_up_to_loop_val (max : Str) : ∀ (k : Nat) (count : Usize),
    count.val + k = 5 →
      ∃ c : Usize, model.ProtocolVersion.count_known_up_to_loop max count = ok c ∧
        c.val = count.val +
          ((knownTexts.drop count.val).takeWhile (fun t => decide (utf8Bytes t ≤ max.val))).length
  | 0, count, h => by
    have hn : knownTexts[count.val]? = none := List.getElem?_eq_none (by
      simp only [knownTexts, List.length_cons, List.length_nil]; omega)
    have hd : knownTexts.drop count.val = [] := List.drop_eq_nil_of_le (by
      simp only [knownTexts, List.length_cons, List.length_nil]; omega)
    refine ⟨count, ?_, by simp only [hd, List.takeWhile_nil, List.length_nil, Nat.add_zero]⟩
    rw [count_known_up_to_loop_eq, model.ProtocolVersion.count_known_up_to_loop.body,
      known_at_most_eq, bind_ok, match_known_versions_eq, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  | k + 1, count, h => by
    have hlt : count.val < knownTexts.length := by
      simp only [knownTexts, List.length_cons, List.length_nil]; omega
    have hd := List.drop_eq_getElem_cons hlt
    have hm : (match some knownTexts[count.val] with
        | some t => decide (utf8Bytes t ≤ max.val)
        | none => false) = decide (utf8Bytes knownTexts[count.val] ≤ max.val) := rfl
    rw [count_known_up_to_loop_eq, model.ProtocolVersion.count_known_up_to_loop.body,
      known_at_most_eq, bind_ok, match_known_versions_eq, List.getElem?_eq_getElem hlt, hm, hd]
    by_cases hp : utf8Bytes knownTexts[count.val] ≤ max.val
    · obtain ⟨c1, hc1, hc1v⟩ := Proofs.External.WP.exists_ok_of_spec
        (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      simp only [UScalar.ofNatCore_val_eq] at hc1v
      obtain ⟨c, hc, hcv⟩ := count_known_up_to_loop_val max k c1 (by omega)
      refine ⟨c, ?_, ?_⟩
      · simp only [hp, decide_true, ↓reduceIte, hc1, bind_ok, hc]
      · rw [hcv, hc1v, List.takeWhile_cons_of_pos
          (p := fun t => decide (utf8Bytes t ≤ max.val)) (decide_eq_true hp), List.length_cons]
        omega
    · refine ⟨count, ?_, ?_⟩
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      · rw [List.takeWhile_cons_of_neg
          (p := fun t => decide (utf8Bytes t ≤ max.val))
            (by simpa only [decide_eq_true_eq] using hp),
          List.length_nil, Nat.add_zero]

/-- The known texts are strictly ascending, so the texts `≤ m` are a prefix: the filter is the
`take_while`. -/
theorem filter_knownTexts_eq_takeWhile (m : List U8) :
    knownTexts.filter (fun t => decide (utf8Bytes t ≤ m)) =
      knownTexts.takeWhile (fun t => decide (utf8Bytes t ≤ m)) := by
  have h1 : utf8Bytes "2024-11-05" < utf8Bytes "2025-03-26" := by decide +kernel
  have h2 : utf8Bytes "2025-03-26" < utf8Bytes "2025-06-18" := by decide +kernel
  have h3 : utf8Bytes "2025-06-18" < utf8Bytes "2025-11-25" := by decide +kernel
  have h4 : utf8Bytes "2025-11-25" < utf8Bytes "2026-07-28" := by decide +kernel
  have i1 := fun h => le_trans (c := m) h1.le h
  have i2 := fun h => le_trans (c := m) h2.le h
  have i3 := fun h => le_trans (c := m) h3.le h
  have i4 := fun h => le_trans (c := m) h4.le h
  simp only [knownTexts, List.filter_cons, List.takeWhile_cons, List.filter_nil,
    List.takeWhile_nil, decide_eq_true_eq]
  by_cases a4 : utf8Bytes "2026-07-28" ≤ m
  · simp only [i1 (i2 (i3 (i4 a4))), i2 (i3 (i4 a4)), i3 (i4 a4), i4 a4, a4, ↓reduceIte]
  by_cases a3 : utf8Bytes "2025-11-25" ≤ m
  · simp only [i1 (i2 (i3 a3)), i2 (i3 a3), i3 a3, a3, a4, ↓reduceIte]
  by_cases a2 : utf8Bytes "2025-06-18" ≤ m
  · simp only [i1 (i2 a2), i2 a2, a2, a3, a4, ↓reduceIte]
  by_cases a1 : utf8Bytes "2025-03-26" ≤ m
  · simp only [i1 a1, a1, a2, a3, a4, ↓reduceIte]
  by_cases a0 : utf8Bytes "2024-11-05" ≤ m
  · simp only [a0, a1, a2, a3, a4, ↓reduceIte]
  · simp only [a0, a1, a2, a3, a4, ↓reduceIte]

/-- A `take_while` prefix is the `take` of its length. -/
theorem take_length_takeWhile {α : Type} (p : α → Bool) (l : List α) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  have h := List.take_left' (l₁ := l.takeWhile p) (l₂ := l.dropWhile p) rfl
  rwa [List.takeWhile_append_dropWhile] at h

/-- At the `i`-th known text, the known texts `≤` it are the first `i + 1`. -/
theorem length_filter_of_getElem?_eq (t : String) :
    ∀ i, knownTexts[i]? = some t →
      (knownTexts.filter fun s => decide (utf8Bytes s ≤ utf8Bytes t)).length = i + 1
  | 0, h => by cases Option.some.inj h; decide +kernel
  | 1, h => by cases Option.some.inj h; decide +kernel
  | 2, h => by cases Option.some.inj h; decide +kernel
  | 3, h => by cases Option.some.inj h; decide +kernel
  | 4, h => by cases Option.some.inj h; decide +kernel
  | _ + 5, h => by cases h

end Proofs.Model.Initialization

namespace rmcp.model.ProtocolVersion

/-! ## `ProtocolVersion` (upstream lines 156–270) -/

/-- **Spec theorem for `rmcp::model::ProtocolVersion::default`** (I01, intermediate)

`ProtocolVersion::default()` is `Self::LATEST` (upstream lines 156–160), which is
`V_2026_07_28` (line 176), the borrowed text `"2026-07-28"` (line 169). Never fails. No premise.
This version has no handshake (it is `NO_INITIALIZE`, line 183; see `has_initialize`).
Placement: intermediate (called by `InitializeRequestParams::new`,
`InitializeResult::new` and the `Default` impls of both), `Internal`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.ProtocolVersion) =>
      result = V_2026_07_28 ∧ result = LATEST ∧ versionBytes result = utf8Bytes "2026-07-28" ⦄ := by
  rw [rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default, WP.spec_ok]
  unfold rmcp.model.ProtocolVersion.LATEST
  refine ⟨rfl, rfl, ?_⟩
  rw [Proofs.Model.Meta.V_2026_07_28_eq]
  exact Proofs.External.Utf8.toStr_val _ _

/-- **Spec theorem for `rmcp::model::ProtocolVersion::as_str`** (I02, intermediate)

The UTF-8 bytes of the version's text (`&self.0`, upstream lines 213–215, the `Deref` of
`Cow<'static, str>`: the borrowed `&str`, or the owned `String` borrowed as `&str`). Premise:
`VersionFits self` (an owned text has at most `usize::MAX` bytes; every Rust `String` does; the
exact success condition of the model of `String::borrow`). Placement: intermediate (called by
`has_initialize`, `known_up_to`, the patch-only `known_at_most`, and `meta.rs`), `Internal`. -/
@[step]
theorem as_str_spec (self : model.ProtocolVersion) (h_fits : VersionFits self) :
    as_str self ⦃ (result : Str) =>
      result.val = versionBytes self ⦄ := by
  obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok self h_fits
  rw [hs, WP.spec_ok]
  exact hsv

/-- **I02 failure companion (Lean only)**: an owned text of more than `usize::MAX` UTF-8 bytes
makes `as_str` fail with `maximumSizeExceeded` (the model of `String::borrow`, which no Rust
`String` reaches). Placement: `Internal`. -/
theorem as_str_fail (self : model.ProtocolVersion) (h_fits : ¬ VersionFits self) :
    as_str self = fail .maximumSizeExceeded := by
  cases self with
  | Borrowed b => exact absurd (Proofs.Model.Meta.versionFits_borrowed b) h_fits
  | Owned o =>
    have ho : Usize.max < o.utf8ByteSize := by
      by_contra hc
      exact h_fits fun s hs => by cases hs; exact Nat.le_of_not_lt hc
    exact alloc.string.String.Insts.CoreOpsDerefDerefStr.deref_fail o ho

/-- **Spec theorem for `rmcp::model::ProtocolVersion::has_initialize`** (I03)

`true` exactly when the UTF-8 bytes of the version's text are lexicographically less than those of
`"2026-07-28"` (`self.as_str() < Self::NO_INITIALIZE.as_str()`, upstream lines 230–232; the
`PartialOrd` of `str` is the byte order; `NO_INITIALIZE` is `V_2026_07_28`, lines 169, 183). The
comparison is of bytes for every string, not of dates: `""`, `"10000-01-01"` and `"1.0"` give
`true`; `"2026-07-28-draft"`, `"draft"` and `"DRAFT-2026"` give `false` (recorded behaviour IR1).
Premise: `VersionFits self` (as `as_str`). Placement: top-level, `Specs`. -/
@[step]
theorem has_initialize_spec (self : model.ProtocolVersion) (h_fits : VersionFits self) :
    has_initialize self ⦃ (result : Bool) =>
      result = decide (versionBytes self < utf8Bytes "2026-07-28") ⦄ := by
  rw [Proofs.Model.Initialization.has_initialize_eq self h_fits, WP.spec_ok]

/-- **I03 failure companion (Lean only)**: an owned text of more than `usize::MAX` UTF-8 bytes
makes `has_initialize` fail with `maximumSizeExceeded` (`self.as_str()`, line 231, evaluated
first; no Rust `String` reaches the bound). Placement: top-level, `Specs`. -/
theorem has_initialize_fail (self : model.ProtocolVersion) (h_fits : ¬ VersionFits self) :
    has_initialize self = fail .maximumSizeExceeded := by
  simp only [has_initialize, as_str_fail self h_fits, bind_fail]

/-- **Spec theorem for `rmcp::model::ProtocolVersion::known_up_to`** (I04)

The known versions up to `max`, oldest first, as a prefix of `KNOWN_VERSIONS` (the same constants,
borrowed from the static list): the result is the first `n` entries of `KNOWN_VERSIONS`, and their
texts are exactly the known texts `"2024-11-05"`, `"2025-03-26"`, `"2025-06-18"`, `"2025-11-25"`,
`"2026-07-28"` (lines 204–210, oldest first) whose UTF-8 bytes are lexicographically `≤` the bytes
of `max` (upstream lines 263–269: `take_while(version.as_str() <= max.as_str()).count()`, then
`&KNOWN_VERSIONS[..count]`; patched lines 265–284, hunk K1, the same count by a loop). As the list
is strictly ascending in byte order, the `take_while` prefix is this filter. `max` need not be
known; the comparison is of bytes, not dates (`"10000-01-01"` gives `[]`, `"9"` and `"draft"` give
all five; recorded behaviour IR2). Premise: `VersionFits max` (as `as_str`). Placement: top-level,
`Specs` (patch-17, hunk K1). -/
@[step]
theorem known_up_to_spec (max : model.ProtocolVersion) (h_fits : VersionFits max) :
    known_up_to max ⦃ (result : Slice model.ProtocolVersion) =>
      result.val = KNOWN_VERSIONS.val.take result.val.length ∧
      result.val.map versionBytes =
        (["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"].filter
          (fun t => decide (utf8Bytes t ≤ versionBytes max))).map utf8Bytes ⦄ := by
  obtain ⟨s, hs, hsv⟩ := Proofs.Model.Meta.exists_as_str_eq_ok max h_fits
  obtain ⟨c, hc, hcv⟩ := Proofs.Model.Initialization.count_known_up_to_loop_val s 5 0#usize rfl
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at hcv
  have hc5 : c.val ≤ KNOWN_VERSIONS.length := by
    rw [hcv, Slice.length, Proofs.Model.Initialization.known_versions_length]
    exact (List.takeWhile_sublist _).length_le
  obtain ⟨r, hr, hrv, -⟩ := Proofs.External.WP.exists_ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := c }
      KNOWN_VERSIONS hc5)
  have hcount : count_known_up_to s = ok c := hc
  simp only [known_up_to, hs, hcount, bind_ok, Slice.index_SliceIndexRangeToUsizeSliceInst, hr,
    WP.spec_ok, hrv, List.slice, List.drop_zero, Nat.sub_zero]
  refine ⟨?_, ?_⟩
  · rw [List.length_take, Nat.min_eq_left hc5]
  · rw [List.map_take, Proofs.Model.Initialization.map_versionBytes_known_versions,
      ← List.map_take, hcv, Proofs.Model.Initialization.take_length_takeWhile,
      ← Proofs.Model.Initialization.filter_knownTexts_eq_takeWhile, hsv]
    rfl

/-- **I04 failure companion (Lean only)**: an owned `max` of more than `usize::MAX` UTF-8 bytes
makes `known_up_to` fail with `maximumSizeExceeded` (`max.as_str()`, patched line 266, before
any comparison; upstream line 266 evaluates `max.as_str()` inside each comparison, after the
`version.as_str()` of a borrowed constant, which never fails, so the outcome is the same; no Rust
`String` reaches the bound). Placement: top-level, `Specs`. -/
theorem known_up_to_fail (max : model.ProtocolVersion) (h_fits : ¬ VersionFits max) :
    known_up_to max = fail .maximumSizeExceeded := by
  simp only [known_up_to, as_str_fail max h_fits, bind_fail]

/-- **Spec theorem for `rmcp::model::ProtocolVersion::count_known_up_to`** (I04a, private,
patch-only)

The number of known version texts (`"2024-11-05"`, `"2025-03-26"`, `"2025-06-18"`,
`"2025-11-25"`, `"2026-07-28"`, `KNOWN_VERSIONS`, upstream lines 204–210) whose UTF-8 bytes are
lexicographically `≤` the bytes `max` (patched lines 274–280: `count` from 0, incremented while
`known_at_most(count, max)`; hunk K1 of translation patch 17). The loop stops at the first text
above `max` or after five; as the list is strictly ascending, that is the number of texts `≤ max`.
Any bytes `max` (no UTF-8 premise). No premise. Placement: patch-only, reached from
`known_up_to` only; `Internal`. -/
@[step]
theorem count_known_up_to_spec (max : Str) :
    count_known_up_to max ⦃ (result : Std.Usize) =>
      result.val =
        (["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"].filter
          (fun t => decide (utf8Bytes t ≤ max.val))).length ⦄ := by
  obtain ⟨c, hc, hcv⟩ := Proofs.Model.Initialization.count_known_up_to_loop_val max 5 0#usize rfl
  rw [count_known_up_to, hc, WP.spec_ok, hcv]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add]
  exact congrArg List.length
    (Proofs.Model.Initialization.filter_knownTexts_eq_takeWhile max.val).symm

/-- **Spec theorem for `rmcp::model::ProtocolVersion::known_at_most`** (I04b, private,
patch-only)

`true` exactly when `index` is a position of `KNOWN_VERSIONS` (five entries, upstream lines
204–210) and that entry's text is lexicographically `≤` the bytes `max` (patched lines 282–284:
`index < Self::KNOWN_VERSIONS.len() && Self::KNOWN_VERSIONS[index].as_str() <= max`, the index
checked first, so no out-of-bounds access). No premise. Placement: patch-only, reached from
`count_known_up_to` only; `Internal`. -/
@[step]
theorem known_at_most_spec (index : Std.Usize) (max : Str) :
    known_at_most index max ⦃ (result : Bool) =>
      result =
        match KNOWN_VERSIONS.val[index.val]? with
        | some v => decide (versionBytes v ≤ max.val)
        | none => false ⦄ := by
  rw [Proofs.Model.Initialization.known_at_most_eq, WP.spec_ok]

end rmcp.model.ProtocolVersion

namespace rmcp.model.InitializeRequestParams

/-! ## `InitializeRequestParams` (upstream lines 1248–1263) -/

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::new`** (I05)

Exactly the struct of upstream lines 1250–1257: `meta` is `None`, `protocol_version` is
`ProtocolVersion::default()`, i.e. `V_2026_07_28` (lines 156–160, 176; a version without the
handshake, IR4, bug H49), and `capabilities` and `client_info` are the
arguments, unchanged. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (capabilities : model.capabilities.ClientCapabilities)
    (client_info : model.Implementation) :
    new capabilities client_info ⦃ (result : model.InitializeRequestParams) =>
      result =
        { «meta» := none, protocol_version := model.ProtocolVersion.V_2026_07_28, capabilities,
          client_info } ⦄ := by
  simp only [rmcp.model.InitializeRequestParams.new,
    rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default, bind_ok, WP.spec_ok]
  unfold rmcp.model.ProtocolVersion.LATEST
  rfl

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::with_protocol_version`** (I06)

`self` with `protocol_version` replaced by the argument, every other field unchanged (upstream
lines 1259–1262). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_protocol_version_spec (self : model.InitializeRequestParams)
    (protocol_version : model.ProtocolVersion) :
    with_protocol_version self protocol_version ⦃ (result : model.InitializeRequestParams) =>
      result = { self with protocol_version := protocol_version } ⦄ := by
  simp only [rmcp.model.InitializeRequestParams.with_protocol_version, WP.spec_ok]

end rmcp.model.InitializeRequestParams

namespace rmcp.model.InitializeResult

/-! ## `InitializeResult` (upstream lines 1296–1325) -/

/-- **Spec theorem for `rmcp::model::InitializeResult::new`** (I07)

Exactly the struct of upstream lines 1298–1306: `protocol_version` is `ProtocolVersion::default()`,
i.e. `V_2026_07_28` (lines 156–160, 176; IR4, bug H49), `capabilities` the argument,
`server_info` is `Implementation::from_build_env()` (lines 1721–1730), i.e. name `"rmcp"` and
version `"3.10.0"` (the crate name and version of rmcp itself at `7caec76`, not the application's,
IR3, bug H48) with every optional field `None`, and `instructions` and `meta` are
`None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem new_spec (capabilities : model.capabilities.ServerCapabilities) :
    new capabilities ⦃ (result : model.InitializeResult) =>
      result =
        { protocol_version := model.ProtocolVersion.V_2026_07_28, capabilities,
          server_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none },
          instructions := none, «meta» := none } ⦄ := by
  simp only [rmcp.model.InitializeResult.new,
    rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, bind_ok,
    WP.spec_ok]
  unfold rmcp.model.ProtocolVersion.LATEST
  rfl

/-- **Spec theorem for `rmcp::model::InitializeResult::with_instructions`** (I08)

`self` with `instructions := Some(instructions.into())`, every other field unchanged (upstream
lines 1309–1312); an empty string gives `Some("")` (recorded behaviour IR9). Premise: the caller's
conversion returns `instructions_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_instructions_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.InitializeResult) (instructions : T0) (instructions_string : String)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = ok instructions_string) :
    with_instructions coreconvertIntoT0StringInst self instructions ⦃
      (result : model.InitializeResult) =>
      result = { self with instructions := some instructions_string } ⦄ := by
  simp only [rmcp.model.InitializeResult.with_instructions, h_instructions_into, bind_ok,
    WP.spec_ok]

/-- **I08 failure companion**: if the caller's conversion fails with `e`, `with_instructions`
fails with `e` (line 1310, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_instructions_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.InitializeResult) (instructions : T0) (e : Error)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = fail e) :
    with_instructions coreconvertIntoT0StringInst self instructions = fail e := by
  simp only [rmcp.model.InitializeResult.with_instructions, h_instructions_into, bind_fail]

/-- **Spec theorem for `rmcp::model::InitializeResult::with_server_info`** (I09)

`self` with `server_info` replaced by the argument, every other field unchanged (upstream lines
1315–1318). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_server_info_spec (self : model.InitializeResult)
    (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.InitializeResult) =>
      result = { self with server_info } ⦄ := by
  simp only [rmcp.model.InitializeResult.with_server_info, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::InitializeResult::with_protocol_version`** (I10)

`self` with `protocol_version` replaced by the argument, every other field unchanged (upstream
lines 1321–1324). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_protocol_version_spec (self : model.InitializeResult)
    (protocol_version : model.ProtocolVersion) :
    with_protocol_version self protocol_version ⦃ (result : model.InitializeResult) =>
      result = { self with protocol_version := protocol_version } ⦄ := by
  simp only [rmcp.model.InitializeResult.with_protocol_version, WP.spec_ok]

end rmcp.model.InitializeResult

namespace rmcp.model.ServerPeerInfo

/-! ## `ServerPeerInfo` (upstream lines 1404–1439) -/

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::new`** (I11)

Exactly the struct of upstream lines 1406–1414: `protocol_version` and `capabilities` are the
arguments; `server_info`, `instructions` and `meta` are `None`. No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec (protocol_version : model.ProtocolVersion)
    (capabilities : model.capabilities.ServerCapabilities) :
    new protocol_version capabilities ⦃ (result : model.ServerPeerInfo) =>
      result =
        { protocol_version := protocol_version, capabilities, server_info := none,
          instructions := none, «meta» := none } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::with_server_info`** (I12)

`self` with `server_info := Some(server_info)`, every other field unchanged (upstream lines
1417–1420). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_server_info_spec (self : model.ServerPeerInfo)
    (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.ServerPeerInfo) =>
      result = { self with server_info := some server_info } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.with_server_info, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::with_instructions`** (I13)

`self` with `instructions := Some(instructions.into())`, every other field unchanged (upstream
lines 1423–1426); an empty string gives `Some("")` (recorded behaviour IR9). Premise: the caller's
conversion returns `instructions_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_instructions_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ServerPeerInfo) (instructions : T0) (instructions_string : String)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = ok instructions_string) :
    with_instructions coreconvertIntoT0StringInst self instructions ⦃
      (result : model.ServerPeerInfo) =>
      result = { self with instructions := some instructions_string } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.with_instructions, h_instructions_into, bind_ok, WP.spec_ok]

/-- **I13 failure companion**: if the caller's conversion fails with `e`, `with_instructions`
fails with `e` (line 1424, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_instructions_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.ServerPeerInfo) (instructions : T0) (e : Error)
    (h_instructions_into : coreconvertIntoT0StringInst.into instructions = fail e) :
    with_instructions coreconvertIntoT0StringInst self instructions = fail e := by
  simp only [rmcp.model.ServerPeerInfo.with_instructions, h_instructions_into, bind_fail]

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::from`** (I14, `From<InitializeResult>`)

Every field of the `InitializeResult` moved to the field of the same name, the server info
wrapped in `Some` (upstream lines 1429–1439): `protocol_version`, `capabilities`, `instructions`
and `meta` unchanged, `server_info := Some(result.server_info)`. The Rust parameter is named
`result`; the postcondition's binder is `peer_info`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreConvertFromInitializeResult.from_spec (result : model.InitializeResult) :
    Insts.CoreConvertFromInitializeResult.from result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := result.protocol_version, capabilities := result.capabilities,
          server_info := some result.server_info, instructions := result.instructions,
          «meta» := result.meta } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from, WP.spec_ok]

end rmcp.model.ServerPeerInfo

namespace rmcp.model

/-! ## The server-information `_meta` helpers (upstream lines 1495–1506, hunks D1, D2) -/

/-- **Spec theorem for `rmcp::model::server_info_from_meta`** (I16a, private)

`None` if `meta` has no key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream
line 1495); otherwise the opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value
`v`, unopened (upstream lines 1497–1500:
`meta.get(KEY).and_then(|value| serde_json::from_value(value.clone()).ok())`; patched lines
1516–1519, hunk D1, the same expression in `prim::implementation_from_value`, patched lines
3713–3715). A value that does not decode also gives `None` (recorded behaviour IR5). Premise (K),
reached keys fit: every key that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (the model of
`Map::get`, `ExtModel.HashMap.find`, borrows each key as `&str` in entry order until one has the
bytes of the literal; the `Borrow<str>` model of `String` fails above `Usize.max` bytes). It is
exactly the success condition; `server_info_from_meta_fail` is the other case, and
`server_info_from_meta_spec_of_keys_fit` restates this under "every key fits". The `takeWhile` order
is the entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where
`Map::get` is a `BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map
(no Rust `String` exceeds `usize::MAX` bytes). Placement: private (called by
`DiscoverResult::server_info`), `Internal` (patch-17, hunk D1). -/
@[step]
theorem server_info_from_meta_spec («meta» : model.meta.MetaObject)
    (h_keys : ∀ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  rw [Proofs.Model.Initialization.server_info_from_meta_eq_of_takeWhile «meta» h_keys, WP.spec_ok]

/-- **I16a failure companion (Lean only)**: if a key that the lookup borrows before the first key
equal to `"io.modelcontextprotocol/serverInfo"` has more than `usize::MAX` UTF-8 bytes,
`server_info_from_meta` fails with `maximumSizeExceeded` (the `Borrow<str>` model of `String` on
that key, in `meta.get(KEY)`, upstream line 1498; patched line 1517). With
`server_info_from_meta_spec` this covers every input. The `takeWhile` order is the entry-list order
of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a `BTreeMap`
search); the premise is a Lean-only size condition, met by every Rust map (no Rust `String` exceeds
`usize::MAX` bytes). Placement: `Internal` (patch-17, hunk D1). -/
theorem server_info_from_meta_fail («meta» : model.meta.MetaObject)
    (h_big : ∃ e ∈ «meta».entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info_from_meta «meta» = fail .maximumSizeExceeded := by
  exact Proofs.Model.Initialization.server_info_from_meta_eq_fail «meta» h_big

/-- **I16a under "every key fits"**: when every key of `meta` has at most `usize::MAX` UTF-8
bytes (`KeysFit`, met by every Rust map), `server_info_from_meta` returns `None` if `meta` has no
key `"io.modelcontextprotocol/serverInfo"`, and otherwise the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value that does not
decode also gives `None`, recorded behaviour IR5; upstream lines 1497–1500, patched lines
1516–1519, hunk D1). A corollary of `server_info_from_meta_spec`: the premise implies its premise
(the `takeWhile` entries are entries of `meta`). Placement: `Internal` (patch-17, hunk D1). -/
theorem server_info_from_meta_spec_of_keys_fit («meta» : model.meta.MetaObject)
    (h_keys : KeysFit «meta») :
    server_info_from_meta «meta» ⦃ (result : Option model.Implementation) =>
      result =
        (mapLookup «meta» "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  rw [Proofs.Model.Initialization.server_info_from_meta_eq «meta» h_keys, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::set_server_info_on_meta`** (I17a, private)

`meta` with the key `"io.modelcontextprotocol/serverInfo"` (`SERVER_INFO_META_KEY`, upstream line
1495) set to the opaque outcome `ExtModel.encodeImplementation server_info`, unopened, every other
key unchanged, sorted if `meta` was (`Inserted`; upstream lines 1502–1506:
`serde_json::to_value(server_info).expect(..)`, then `meta.insert(KEY.to_owned(), value)`, an
earlier value replaced; patched lines 1521–1524, hunk D2, the same expression in
`prim::implementation_to_value`, patched lines 3717–3719). The `expect` never panics (`to_value` of
an `Implementation` is `Ok`). `Inserted` determines the entries for a sorted map (every Rust
`BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not stated. No
premise. Placement: private (called by `DiscoverResult::set_server_info`), `Internal` (patch-17,
hunk D2). -/
@[step]
theorem set_server_info_on_meta_spec («meta» : model.meta.MetaObject)
    (server_info : model.Implementation) :
    set_server_info_on_meta «meta» server_info ⦃ (result : model.meta.MetaObject) =>
      Inserted «meta» "io.modelcontextprotocol/serverInfo"
        (ExtModel.encodeImplementation server_info) result ⦄ := by
  rw [Proofs.Model.Initialization.set_server_info_on_meta_eq, WP.spec_ok]
  exact Proofs.Model.Meta.inserted_mapInsert _ _ _

end rmcp.model

namespace rmcp.model.DiscoverResult

/-! ## `DiscoverResult` (upstream lines 1508–1574) -/

/-- **Spec theorem for `rmcp::model::DiscoverResult::new`** (I15)

Exactly the struct of upstream lines 1510–1520 ("a non-cacheable private discovery result"):
`result_type` is `ResultType::COMPLETE` (the borrowed text `"complete"`), `supported_versions` and
`capabilities` are the arguments, unchanged (duplicates and order kept), `instructions` is `None`,
`ttl_ms` is 0, `cache_scope` is `Private`, `meta` is `None`. No premise. Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (capabilities : model.capabilities.ServerCapabilities) :
    new supported_versions capabilities ⦃ (result : model.DiscoverResult) =>
      result =
        { result_type := model.ResultType.COMPLETE, supported_versions, capabilities,
          instructions := none, ttl_ms := 0#u64, cache_scope := .Private, «meta» := none } ⦄ := by
  simp only [rmcp.model.DiscoverResult.new, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::DiscoverResult::server_info`** (I16, intermediate)

`None` if `self.meta` is `None` (the `?` of upstream line 1524); otherwise `None` if the map has no
key `"io.modelcontextprotocol/serverInfo"`, and else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (`server_info_from_meta`,
upstream lines 1497–1500, `serde_json::from_value(value.clone()).ok()`; patched through hunk D1). An
absent meta, an absent key and a value that does not decode all give `None` (recorded behaviour
IR5). Premise (K), reached keys fit, on `self.meta = Some(m)` only: every key of `m` that the lookup
borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has at most
`usize::MAX` UTF-8 bytes (as `server_info_from_meta_spec`). It is exactly the success condition;
`server_info_fail` is the other case, and `server_info_spec_of_keys_fit` restates this under "every
key fits". The `takeWhile` order is the entry-list order of the Lean model `ExtModel.HashMap.find`,
with no meaning in Rust (where `Map::get` is a `BTreeMap` search); the premise is a Lean-only size
condition, met by every Rust map (no Rust `String` exceeds `usize::MAX` bytes). Placement:
intermediate (called by `ServerPeerInfo::from_discover_result`), `Internal` (patch-17). -/
@[step]
theorem server_info_spec (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m →
      ∀ e ∈ m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  rw [Proofs.Model.Initialization.server_info_eq_of_takeWhile self h_keys, WP.spec_ok]

/-- **I16 failure companion (Lean only)**: if `self.meta` is `Some(m)` and a key of `m` that the
lookup borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has more than
`usize::MAX` UTF-8 bytes, `server_info` fails with `maximumSizeExceeded` (through
`server_info_from_meta`, upstream lines 1523–1525, 1497–1500; the `Borrow<str>` model of `String` on
that key). With `server_info_spec` this covers every input. The `takeWhile` order is the entry-list
order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a
`BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map (no Rust
`String` exceeds `usize::MAX` bytes). Placement: `Internal` (patch-17). -/
theorem server_info_fail (self : model.DiscoverResult) (m : model.meta.MetaObject)
    (h_meta : self.meta = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    server_info self = fail .maximumSizeExceeded := by
  exact Proofs.Model.Initialization.server_info_eq_fail self m h_meta h_big

/-- **I16 under "every key fits"**: when `self.meta`, if present, has every key of at most
`usize::MAX` UTF-8 bytes (`KeysFit`, met by every Rust map), `server_info` returns `None` if
`self.meta` is `None` or has no key `"io.modelcontextprotocol/serverInfo"`, and otherwise the
opaque outcome `ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (a value
that does not decode also gives `None`, recorded behaviour IR5; upstream lines 1523–1525,
1497–1500; patched through hunk D1). A corollary of `server_info_spec`: the premise implies its
premise (the `takeWhile` entries are entries of the map). Placement: `Internal` (patch-17). -/
theorem server_info_spec_of_keys_fit (self : model.DiscoverResult)
    (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    server_info self ⦃ (result : Option model.Implementation) =>
      result =
        (self.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
          ExtModel.decodeImplementationOwned ⦄ := by
  rw [Proofs.Model.Initialization.server_info_eq self h_keys, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::DiscoverResult::set_server_info`** (I17, intermediate)

`self` with `meta := Some(m)`, every other field unchanged, where `m` is: if `self.meta` is `None`,
the map with the one entry `"io.modelcontextprotocol/serverInfo"` ↦
`ExtModel.encodeImplementation server_info`; if it is `Some(old)`, `old` with that key set to that
value (an earlier value replaced), every other key unchanged, sorted if `old` was (`Inserted`)
(upstream lines 1528–1530:
`set_server_info_on_meta(self.meta.get_or_insert_default(), server_info)`; lines 1502–1506; patched
through hunk D2). The encoding is the opaque outcome of `serde_json::to_value`, unopened; the
`expect` never panics. `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`);
the entry order of an unsorted map, which exists only in Lean, is not stated. No premise. Placement:
intermediate (called by `with_server_info` and `from_server_info`), `Internal` (patch-17). -/
@[step]
theorem set_server_info_spec (self : model.DiscoverResult) (server_info : model.Implementation) :
    set_server_info self server_info ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject, result = { self with «meta» := some m } ∧
        match self.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo", ExtModel.encodeImplementation server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_info) m ⦄ := by
  rw [Proofs.Model.Initialization.set_server_info_eq, WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  cases self.meta with
  | none => rfl
  | some old => exact Proofs.Model.Meta.inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_server_info`** (I18)

As `set_server_info` on the moved `self` (upstream lines 1533–1536): `self` with `meta := Some(m)`,
every other field unchanged, where `m` is the one-entry map `"io.modelcontextprotocol/serverInfo"` ↦
`ExtModel.encodeImplementation server_info` if `self.meta` is `None`, and otherwise the old map with
that key set to that value (an earlier value replaced, every other key unchanged, sorted if the old
map was; `Inserted`). The encoding is the opaque outcome of `serde_json::to_value` (lines
1502–1506), unopened. `Inserted` determines the entries for a sorted map (every Rust `BTreeMap`);
the entry order of an unsorted map, which exists only in Lean, is not stated. No premise. Placement:
top-level, `Specs` (patch-17). -/
@[step]
theorem with_server_info_spec (self : model.DiscoverResult) (server_info : model.Implementation) :
    with_server_info self server_info ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject, result = { self with «meta» := some m } ∧
        match self.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo", ExtModel.encodeImplementation server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_info) m ⦄ := by
  rw [rmcp.model.DiscoverResult.with_server_info, Proofs.Model.Initialization.set_server_info_eq,
    WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  cases self.meta with
  | none => rfl
  | some old => exact Proofs.Model.Meta.inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::DiscoverResult::from_server_info`** (I19)

The discovery result built from a server configuration (upstream lines 1539–1561): `result_type`
`COMPLETE`, `supported_versions` the argument, `capabilities` and `instructions` those of
`server_config`, `ttl_ms` 0, `cache_scope` `Private`, and `meta := Some(m)`, where `m` is the
configuration's `meta` with the key `"io.modelcontextprotocol/serverInfo"` set to
`ExtModel.encodeImplementation server_config.server_info` (the one-entry map if the configuration
has no meta; otherwise an earlier value under the key replaced, every other key unchanged, sorted if
the old map was; `Inserted`), through `set_server_info` (lines 1528–1530, 1502–1506; patched through
hunk D2). `server_config.protocol_version` is dropped (the `..` of line 1548; recorded behaviour
IR6). The encoding is the opaque outcome of `serde_json::to_value`, unopened. `Inserted` determines
the entries for a sorted map (every Rust `BTreeMap`); the entry order of an unsorted map, which
exists only in Lean, is not stated. No premise. Placement: top-level, `Specs` (patch-17). -/
@[step]
theorem from_server_info_spec (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) :
    from_server_info supported_versions server_config ⦃ (result : model.DiscoverResult) =>
      ∃ m : model.meta.MetaObject,
        result =
          { result_type := model.ResultType.COMPLETE, supported_versions,
            capabilities := server_config.capabilities,
            instructions := server_config.instructions, ttl_ms := 0#u64,
            cache_scope := .Private, «meta» := some m } ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ := by
  rw [rmcp.model.DiscoverResult.from_server_info, Proofs.Model.Initialization.set_server_info_eq,
    WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  cases server_config.meta with
  | none => rfl
  | some old => exact Proofs.Model.Meta.inserted_mapInsert _ _ _

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_ttl_ms`** (I20)

`self` with `ttl_ms` replaced by the argument (any `u64`, also `u64::MAX`), every other field
unchanged (upstream lines 1564–1567). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_ttl_ms_spec (self : model.DiscoverResult) (ttl_ms : Std.U64) :
    with_ttl_ms self ttl_ms ⦃ (result : model.DiscoverResult) =>
      result = { self with ttl_ms } ⦄ := by
  simp only [rmcp.model.DiscoverResult.with_ttl_ms, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::DiscoverResult::with_cache_scope`** (I21)

`self` with `cache_scope` replaced by the argument, every other field unchanged (upstream lines
1570–1573). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_cache_scope_spec (self : model.DiscoverResult) (cache_scope : model.CacheScope) :
    with_cache_scope self cache_scope ⦃ (result : model.DiscoverResult) =>
      result = { self with cache_scope } ⦄ := by
  simp only [rmcp.model.DiscoverResult.with_cache_scope, WP.spec_ok]

end rmcp.model.DiscoverResult

namespace rmcp.model.ServerPeerInfo

/-- **Spec theorem for `rmcp::model::ServerPeerInfo::from_discover_result`** (I22)

The peer information of a discovery result (upstream lines 1576–1588): `protocol_version` is the
argument, unchecked against `result.supported_versions` (recorded behaviour IR7); `capabilities`,
`instructions` and `meta` are those of `result` (the whole meta, also the server-information key);
`server_info` is `result.server_info()`: `None` if `result.meta` is `None` or has no key
`"io.modelcontextprotocol/serverInfo"`, else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (lines 1523–1525,
1497–1500; patched through hunk D1; an undecodable value also gives `None`, IR5).
`supported_versions`, `ttl_ms`, `cache_scope` and `result_type` are dropped. The Rust parameter is
named `result`; the postcondition's binder is `peer_info`. Premise (K), reached keys fit, on
`result.meta = Some(m)` only: every key of `m` that the lookup borrows before the first key equal to
`"io.modelcontextprotocol/serverInfo"` has at most `usize::MAX` UTF-8 bytes (the model of
`Map::get`, `ExtModel.HashMap.find`, borrows each key as `&str` in entry order until one has the
bytes of the literal; the `Borrow<str>` model of `String` fails above `Usize.max` bytes). It is
exactly the success condition; `from_discover_result_fail` is the other case, and
`from_discover_result_spec_of_keys_fit` restates this under "every key fits". The `takeWhile` order
is the entry-list order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where
`Map::get` is a `BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map
(no Rust `String` exceeds `usize::MAX` bytes). Placement: top-level, `Specs` (patch-17). -/
@[step]
theorem from_discover_result_spec (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult)
    (h_keys : ∀ m, result.meta = some m →
      ∀ e ∈ m.entries.takeWhile
        (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), UsizeFits e.1) :
    from_discover_result protocol_version result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := protocol_version, capabilities := result.capabilities,
          server_info :=
            (result.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
              ExtModel.decodeImplementationOwned,
          instructions := result.instructions, «meta» := result.meta } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.from_discover_result,
    Proofs.Model.Initialization.server_info_eq_of_takeWhile result h_keys, bind_ok, WP.spec_ok]

/-- **I22 failure companion (Lean only)**: if `result.meta` is `Some(m)` and a key of `m` that the
lookup borrows before the first key equal to `"io.modelcontextprotocol/serverInfo"` has more than
`usize::MAX` UTF-8 bytes, `from_discover_result` fails with `maximumSizeExceeded` (in
`result.server_info()`, upstream line 1579, the only fallible step; lines 1523–1525, 1497–1500).
With `from_discover_result_spec` this covers every input. The `takeWhile` order is the entry-list
order of the Lean model `ExtModel.HashMap.find`, with no meaning in Rust (where `Map::get` is a
`BTreeMap` search); the premise is a Lean-only size condition, met by every Rust map (no Rust
`String` exceeds `usize::MAX` bytes). Placement: top-level, `Specs` (patch-17). -/
theorem from_discover_result_fail (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult) (m : model.meta.MetaObject) (h_meta : result.meta = some m)
    (h_big : ∃ e ∈ m.entries.takeWhile
      (fun e => !decide (e.1 = "io.modelcontextprotocol/serverInfo")), ¬ UsizeFits e.1) :
    from_discover_result protocol_version result = fail .maximumSizeExceeded := by
  simp only [rmcp.model.ServerPeerInfo.from_discover_result,
    Proofs.Model.Initialization.server_info_eq_fail result m h_meta h_big, bind_fail]

/-- **I22 under "every key fits"**: when the meta of `result`, if present, has every key of at
most `usize::MAX` UTF-8 bytes (`KeysFit`, met by every Rust map), `from_discover_result` returns
the struct with `protocol_version` the argument (unchecked against `result.supported_versions`,
recorded behaviour IR7), `capabilities`, `instructions` and `meta` those of `result` (the whole
meta, also the server-information key), and `server_info` equal to `None` if `result.meta` is
`None` or has no key `"io.modelcontextprotocol/serverInfo"`, else the opaque outcome
`ExtModel.decodeImplementationOwned v` of the stored value `v`, unopened (an undecodable value
also gives `None`, IR5); `supported_versions`, `ttl_ms`, `cache_scope` and `result_type` are
dropped (upstream lines 1576–1588, 1523–1525, 1497–1500; patched through hunk D1). The Rust
parameter is named `result`; the postcondition's binder is `peer_info`. A corollary of
`from_discover_result_spec`: the premise implies its premise (the `takeWhile` entries are entries
of the map). Placement: top-level, `Specs` (patch-17). -/
theorem from_discover_result_spec_of_keys_fit (protocol_version : model.ProtocolVersion)
    (result : model.DiscoverResult) (h_keys : ∀ m, result.meta = some m → KeysFit m) :
    from_discover_result protocol_version result ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info =
        { protocol_version := protocol_version, capabilities := result.capabilities,
          server_info :=
            (result.meta.bind fun m => mapLookup m "io.modelcontextprotocol/serverInfo").bind
              ExtModel.decodeImplementationOwned,
          instructions := result.instructions, «meta» := result.meta } ⦄ := by
  simp only [rmcp.model.ServerPeerInfo.from_discover_result,
    Proofs.Model.Initialization.server_info_eq result h_keys,
    bind_ok, WP.spec_ok]

end rmcp.model.ServerPeerInfo

namespace rmcp.model.InitializeResult

/-! ## The `Default` impls (upstream lines 1590–1613) -/

/-- **Spec theorem for `rmcp::model::InitializeResult::default`** (I23, `Default`)

Exactly the struct of upstream lines 1592–1600: `protocol_version` `V_2026_07_28`
(`ProtocolVersion::default()`, IR4, bug H49), `capabilities` the derived
`ServerCapabilities::default()` (every field `None`; `capabilities.rs`), `server_info`
`Implementation::from_build_env()`, i.e. name `"rmcp"`, version `"3.10.0"`, every optional field
`None` (IR3, bug H48), `instructions` and `meta` `None`. No premise. Placement:
top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.InitializeResult) =>
      result =
        { protocol_version := model.ProtocolVersion.V_2026_07_28,
          capabilities :=
            { experimental := none, extensions := none, logging := none, completions := none,
              prompts := none, resources := none, tools := none },
          server_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none },
          instructions := none, «meta» := none } ⦄ := by
  simp only [rmcp.model.InitializeResult.Insts.CoreDefaultDefault.default,
    rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default,
    model.capabilities.ServerCapabilities.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, bind_ok,
    WP.spec_ok]
  unfold rmcp.model.ProtocolVersion.LATEST
  rfl

end rmcp.model.InitializeResult

namespace rmcp.model.InitializeRequestParams

/-- **Spec theorem for `rmcp::model::InitializeRequestParams::default`** (I24, `Default`)

Exactly the struct of upstream lines 1605–1612: `meta` `None`, `protocol_version` `V_2026_07_28`
(`ProtocolVersion::default()`, IR4, bug H49), `capabilities` the derived
`ClientCapabilities::default()` (every field `None`; `capabilities.rs`), `client_info`
`Implementation::from_build_env()`, i.e. name `"rmcp"`, version `"3.10.0"`, every optional field
`None` (IR3, bug H48). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.InitializeRequestParams) =>
      result =
        { «meta» := none, protocol_version := model.ProtocolVersion.V_2026_07_28,
          capabilities :=
            { experimental := none, extensions := none, roots := none, sampling := none,
              elicitation := none },
          client_info :=
            { «name» := "rmcp", title := none, version := "3.10.0", description := none,
              icons := none, website_url := none } } ⦄ := by
  simp only [rmcp.model.InitializeRequestParams.Insts.CoreDefaultDefault.default,
    rmcp.model.ProtocolVersion.Insts.CoreDefaultDefault.default,
    model.capabilities.ClientCapabilities.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, bind_ok,
    WP.spec_ok]
  unfold rmcp.model.ProtocolVersion.LATEST
  rfl

end rmcp.model.InitializeRequestParams

namespace rmcp.model.Icon

/-! ## `Icon` (upstream lines 1655–1683) -/

/-- **Spec theorem for `rmcp::model::Icon::new`** (I25)

Exactly the struct of upstream lines 1657–1664: `src` is the result of the caller's conversion
(not checked to be a URI, recorded behaviour IR9); `mime_type`, `sizes` and `theme` are `None`.
Premise: the caller's conversion returns `src_string` (caller code). Placement: top-level,
`Specs`. -/
@[step]
theorem new_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (src : T0) (src_string : String)
    (h_src_into : coreconvertIntoT0StringInst.into src = ok src_string) :
    new coreconvertIntoT0StringInst src ⦃ (result : model.Icon) =>
      result = { src := src_string, mime_type := none, sizes := none, theme := none } ⦄ := by
  simp only [rmcp.model.Icon.new, h_src_into, bind_ok, WP.spec_ok]

/-- **I25 failure companion**: if the caller's conversion fails with `e`, `new` fails with `e`
(line 1659, the only fallible step). Placement: top-level, `Specs`. -/
theorem new_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (src : T0) (e : Error) (h_src_into : coreconvertIntoT0StringInst.into src = fail e) :
    new coreconvertIntoT0StringInst src = fail e := by
  simp only [rmcp.model.Icon.new, h_src_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Icon::with_mime_type`** (I26)

`self` with `mime_type := Some(mime_type.into())`, every other field unchanged (upstream lines
1667–1670; not checked to be a MIME type, IR9). Premise: the caller's conversion returns
`mime_type_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_mime_type_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Icon) (mime_type : T0) (mime_type_string : String)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = ok mime_type_string) :
    with_mime_type coreconvertIntoT0StringInst self mime_type ⦃ (result : model.Icon) =>
      result = { self with mime_type := some mime_type_string } ⦄ := by
  simp only [rmcp.model.Icon.with_mime_type, h_mime_type_into, bind_ok, WP.spec_ok]

/-- **I26 failure companion**: if the caller's conversion fails with `e`, `with_mime_type` fails
with `e` (line 1668, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_mime_type_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Icon) (mime_type : T0) (e : Error)
    (h_mime_type_into : coreconvertIntoT0StringInst.into mime_type = fail e) :
    with_mime_type coreconvertIntoT0StringInst self mime_type = fail e := by
  simp only [rmcp.model.Icon.with_mime_type, h_mime_type_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Icon::with_sizes`** (I27)

`self` with `sizes := Some(sizes)`, every other field unchanged (upstream lines 1673–1676); an
empty vector gives `Some(vec![])`, and the strings are not checked against the `WxH`/`"any"` form
of the field doc (line 1646; recorded behaviour IR9). No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_sizes_spec (self : model.Icon) (sizes : alloc.vec.Vec String) :
    with_sizes self sizes ⦃ (result : model.Icon) =>
      result = { self with sizes := some sizes } ⦄ := by
  simp only [rmcp.model.Icon.with_sizes, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::Icon::with_theme`** (I28)

`self` with `theme := Some(theme)`, every other field unchanged (upstream lines 1679–1682). No
premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_theme_spec (self : model.Icon) (theme : model.IconTheme) :
    with_theme self theme ⦃ (result : model.Icon) =>
      result = { self with theme := some theme } ⦄ := by
  simp only [rmcp.model.Icon.with_theme, WP.spec_ok]

end rmcp.model.Icon

namespace rmcp.model.Implementation

/-! ## `Implementation` (upstream lines 1702–1755) -/

/-- **Spec theorem for `rmcp::model::Implementation::default`** (I29, `Default`)

`Self::from_build_env()` (upstream lines 1702–1706; lines 1721–1730): name `"rmcp"` and version
`"3.10.0"`, the crate name and version of rmcp itself at `7caec76` (`env!("CARGO_CRATE_NAME")`,
`env!("CARGO_PKG_VERSION")`, expanded when rmcp is compiled, not the application's; IR3,
bug H48), every optional field `None`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem Insts.CoreDefaultDefault.default_spec :
    Insts.CoreDefaultDefault.default ⦃ (result : model.Implementation) =>
      result =
        { «name» := "rmcp", title := none, version := "3.10.0", description := none,
          icons := none, website_url := none } ⦄ := by
  rw [rmcp.model.Implementation.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::Implementation::new`** (I30)

Exactly the struct of upstream lines 1710–1719: `name` and `version` are the results of the
caller's two conversions (evaluated in this order, lines 1712, 1714); `title`, `description`,
`icons` and `website_url` are `None`. Premise: the caller's conversions return `name_string` and
`version_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem new_spec {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (name_string version_string : String)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_version_into : coreconvertIntoT1StringInst.into version = ok version_string) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version ⦃
      (result : model.Implementation) =>
      result =
        { «name» := name_string, title := none, version := version_string, description := none,
          icons := none, website_url := none } ⦄ := by
  simp only [rmcp.model.Implementation.new, h_name_into, h_version_into, bind_ok, WP.spec_ok]

/-- **I30 failure companion (`name`)**: if the conversion of `name` fails with `e`, `new` fails
with `e` (line 1712 is evaluated first; `version` is not converted). Placement: top-level,
`Specs`. -/
theorem new_fail_name {T0 T1 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (e : Error) (h_name_into : coreconvertIntoT0StringInst.into «name» = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version = fail e := by
  simp only [rmcp.model.Implementation.new, h_name_into, bind_fail]

/-- **I30 failure companion (`version`)**: if `name` converts and the conversion of `version`
fails with `e`, `new` fails with `e` (line 1714 after line 1712). Placement: top-level,
`Specs`. -/
theorem new_fail_version {T0 T1 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreconvertIntoT1StringInst : core.convert.Into T1 String) («name» : T0) (version : T1)
    (name_string : String) (e : Error)
    (h_name_into : coreconvertIntoT0StringInst.into «name» = ok name_string)
    (h_version_into : coreconvertIntoT1StringInst.into version = fail e) :
    new coreconvertIntoT0StringInst coreconvertIntoT1StringInst «name» version = fail e := by
  simp only [rmcp.model.Implementation.new, h_name_into, h_version_into, bind_ok, bind_fail]

/-- **Spec theorem for `rmcp::model::Implementation::from_build_env`** (I31, intermediate)

Exactly the struct of upstream lines 1721–1730: name `"rmcp"` (`env!("CARGO_CRATE_NAME")`) and
version `"3.10.0"` (`env!("CARGO_PKG_VERSION")`, the workspace version at `7caec76`), both expanded
when rmcp itself is compiled and recorded by the translation as literals (IR3, bug H48);
`title`, `description`, `icons` and `website_url` are `None`. Never fails (`to_owned` of two
UTF-8 literals). No premise. Placement: intermediate (called by `InitializeResult::new`, the
`Default` impls of `InitializeResult`, `InitializeRequestParams` and `Implementation`),
`Internal`. -/
@[step]
theorem from_build_env_spec :
    from_build_env ⦃ (result : model.Implementation) =>
      result =
        { «name» := "rmcp", title := none, version := "3.10.0", description := none,
          icons := none, website_url := none } ⦄ := by
  rw [Proofs.Model.Initialization.from_build_env_eq, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::Implementation::with_title`** (I32)

`self` with `title := Some(title.into())`, every other field unchanged (upstream lines
1733–1736). Premise: the caller's conversion returns `title_string` (caller code). Placement:
top-level, `Specs`. -/
@[step]
theorem with_title_spec {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (title : T0) (title_string : String)
    (h_title_into : coreconvertIntoT0StringInst.into title = ok title_string) :
    with_title coreconvertIntoT0StringInst self title ⦃ (result : model.Implementation) =>
      result = { self with title := some title_string } ⦄ := by
  simp only [rmcp.model.Implementation.with_title, h_title_into, bind_ok, WP.spec_ok]

/-- **I32 failure companion**: if the caller's conversion fails with `e`, `with_title` fails with
`e` (line 1734, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_title_fail {T0 : Type} (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (title : T0) (e : Error)
    (h_title_into : coreconvertIntoT0StringInst.into title = fail e) :
    with_title coreconvertIntoT0StringInst self title = fail e := by
  simp only [rmcp.model.Implementation.with_title, h_title_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Implementation::with_description`** (I33)

`self` with `description := Some(description.into())`, every other field unchanged (upstream
lines 1739–1742). Premise: the caller's conversion returns `description_string` (caller code).
Placement: top-level, `Specs`. -/
@[step]
theorem with_description_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (description : T0) (description_string : String)
    (h_description_into : coreconvertIntoT0StringInst.into description = ok description_string) :
    with_description coreconvertIntoT0StringInst self description ⦃
      (result : model.Implementation) =>
      result = { self with description := some description_string } ⦄ := by
  simp only [rmcp.model.Implementation.with_description, h_description_into, bind_ok, WP.spec_ok]

/-- **I33 failure companion**: if the caller's conversion fails with `e`, `with_description`
fails with `e` (line 1740, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_description_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (description : T0) (e : Error)
    (h_description_into : coreconvertIntoT0StringInst.into description = fail e) :
    with_description coreconvertIntoT0StringInst self description = fail e := by
  simp only [rmcp.model.Implementation.with_description, h_description_into, bind_fail]

/-- **Spec theorem for `rmcp::model::Implementation::with_icons`** (I34)

`self` with `icons := Some(icons)`, every other field unchanged (upstream lines 1745–1748); an
empty vector gives `Some(vec![])`. No premise. Placement: top-level, `Specs`. -/
@[step]
theorem with_icons_spec (self : model.Implementation) (icons : alloc.vec.Vec model.Icon) :
    with_icons self icons ⦃ (result : model.Implementation) =>
      result = { self with icons := some icons } ⦄ := by
  simp only [rmcp.model.Implementation.with_icons, WP.spec_ok]

/-- **Spec theorem for `rmcp::model::Implementation::with_website_url`** (I35)

`self` with `website_url := Some(website_url.into())`, every other field unchanged (upstream lines
1751–1754; not checked to be a URL, recorded behaviour IR9). Premise: the caller's conversion
returns `website_url_string` (caller code). Placement: top-level, `Specs`. -/
@[step]
theorem with_website_url_spec {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (website_url : T0) (website_url_string : String)
    (h_website_url_into : coreconvertIntoT0StringInst.into website_url = ok website_url_string) :
    with_website_url coreconvertIntoT0StringInst self website_url ⦃
      (result : model.Implementation) =>
      result = { self with website_url := some website_url_string } ⦄ := by
  simp only [rmcp.model.Implementation.with_website_url, h_website_url_into, bind_ok, WP.spec_ok]

/-- **I35 failure companion**: if the caller's conversion fails with `e`, `with_website_url`
fails with `e` (line 1752, the only fallible step). Placement: top-level, `Specs`. -/
theorem with_website_url_fail {T0 : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (self : model.Implementation) (website_url : T0) (e : Error)
    (h_website_url_into : coreconvertIntoT0StringInst.into website_url = fail e) :
    with_website_url coreconvertIntoT0StringInst self website_url = fail e := by
  simp only [rmcp.model.Implementation.with_website_url, h_website_url_into, bind_fail]

end rmcp.model.Implementation

/-! ## Compositions -/

namespace Proofs.Model.Initialization

open rmcp

/-- A call that fails exactly on a version that does not fit (`has_initialize_fail`,
`known_up_to_fail`) and returns `ok` was given a version that fits. -/
theorem versionFits_of_eq_ok {α : Type} {f : model.ProtocolVersion → Result α}
    {v : model.ProtocolVersion} {x : α}
    (hf : ¬ VersionFits v → f v = fail .maximumSizeExceeded) (h : f v = ok x) :
    VersionFits v := by
  by_contra hv
  rw [hf hv] at h
  exact ok_not_vis (h.symm.trans (Result.fail_eq_vis _))

end Proofs.Model.Initialization

namespace rmcp.model.ProtocolVersion

/-- **`has_initialize` is downward closed** (I03): if `b` has the handshake and the
UTF-8 bytes of `a` are lexicographically `≤` those of `b`, then `a` has it too (both are the
byte comparison `< "2026-07-28"`, upstream lines 230–232). About the translated
`has_initialize`; takes the successful call `has_initialize b = ok true` as a hypothesis (it covers
only that case; `has_initialize_spec` shows when calls succeed). Premise: `VersionFits a` (`a` is
read through `as_str`). Placement: top-level composition, `Specs`. -/
theorem has_initialize_of_le (a b : model.ProtocolVersion) (h_fits : VersionFits a)
    (h_le : versionBytes a ≤ versionBytes b) (h_b : has_initialize b = ok true) :
    has_initialize a ⦃ (result : Bool) =>
      result = true ⦄ := by
  have hb := Proofs.Model.Initialization.versionFits_of_eq_ok (has_initialize_fail b) h_b
  rw [Proofs.Model.Initialization.has_initialize_eq b hb, ok.injEq, decide_eq_true_iff] at h_b
  rw [Proofs.Model.Initialization.has_initialize_eq a h_fits, WP.spec_ok, decide_eq_true_iff]
  exact lt_of_le_of_lt h_le h_b

/-- **`has_initialize` on the five known versions** (I03; upstream test
`has_initialize_splits_known_versions_at_no_initialize`, lines 5204–5213, and the doc test, lines
225–228): over `KNOWN_VERSIONS` (`2024-11-05`, `2025-03-26`, `2025-06-18`, `2025-11-25`,
`2026-07-28`, lines 204–210) the results are `true, true, true, true, false`, so
`NO_INITIALIZE` = `V_2026_07_28` is the first known version without the handshake and
`V_2025_11_25` (`LATEST_WITH_INITIALIZE`, line 201) the newest with it. No premise. Placement:
top-level composition, `Specs`. -/
theorem mapM_has_initialize_known_versions :
    KNOWN_VERSIONS.val.mapM has_initialize = ok [true, true, true, true, false] := by
  rw [Proofs.Model.Initialization.known_versions_val]
  simp only [List.mapM_cons, List.mapM_nil,
    Proofs.Model.Initialization.has_initialize_eq _ (Proofs.Model.Meta.versionFits_borrowed _),
    bind_tc_ok, pure_tc_eq, ok.injEq]
  decide +kernel

/-- **`known_up_to` is monotone** (I04): if the UTF-8 bytes of `a` are lexicographically `≤` those
of `b`, the versions known up to `a` are a prefix of those known up to `b` (both are prefixes of
`KNOWN_VERSIONS` selected by `≤ max`, upstream lines 263–269; patched through hunk K1). About the
translated `known_up_to`; takes the successful calls `known_up_to a = ok ra` and
`known_up_to b = ok rb` as hypotheses (it covers only that case; `known_up_to_spec` shows when calls
succeed). Placement: top-level composition, `Specs`. -/
theorem known_up_to_prefix_of_le (a b : model.ProtocolVersion)
    (ra rb : Slice model.ProtocolVersion) (h_le : versionBytes a ≤ versionBytes b)
    (h_a : known_up_to a = ok ra) (h_b : known_up_to b = ok rb) :
    ra.val <+: rb.val := by
  have ha := Proofs.Model.Initialization.versionFits_of_eq_ok (known_up_to_fail a) h_a
  have hb := Proofs.Model.Initialization.versionFits_of_eq_ok (known_up_to_fail b) h_b
  have sa := known_up_to_spec a ha
  have sb := known_up_to_spec b hb
  rw [h_a, WP.spec_ok] at sa
  rw [h_b, WP.spec_ok] at sb
  obtain ⟨ta, ma⟩ := sa
  obtain ⟨tb, mb⟩ := sb
  rw [ta, tb]
  apply List.take_prefix_take_left
  have la := congrArg List.length ma
  have lb := congrArg List.length mb
  simp only [List.length_map] at la lb
  rw [la, lb]
  refine (List.monotone_filter_right _ fun t ht => ?_).length_le
  simp only [decide_eq_true_eq] at ht ⊢
  exact le_trans ht h_le

/-- **`known_up_to` at a known version** (I04; upstream tests
`known_up_to_includes_the_ceiling_itself` and
`known_up_to_the_newest_version_yields_every_known_version`, lines 5215–5229, and the doc test,
lines 253–261): for the `i`-th entry of `KNOWN_VERSIONS` (lines 204–210), `known_up_to` returns the
first `i + 1` entries (the ceiling itself included). No premise (the entries are borrowed).
Placement: top-level composition, `Specs` (patch-17). -/
theorem known_up_to_getElem_known_versions (i : Nat) (h_i : i < KNOWN_VERSIONS.val.length) :
    known_up_to KNOWN_VERSIONS.val[i] ⦃ (result : Slice model.ProtocolVersion) =>
      result.val = KNOWN_VERSIONS.val.take (i + 1) ⦄ := by
  obtain ⟨r, hr, ht, hm⟩ := Proofs.External.WP.exists_ok_of_spec
    (known_up_to_spec _ (Proofs.Model.Initialization.versionFits_of_mem_known_versions _
      (List.getElem_mem h_i)))
  rw [hr, WP.spec_ok, ht]
  congr 1
  have hl := congrArg List.length hm
  simp only [List.length_map] at hl
  rw [hl]
  obtain ⟨t, hkt, hv⟩ : ∃ t, Proofs.Model.Initialization.knownTexts[i]? = some t ∧
      versionBytes KNOWN_VERSIONS.val[i] = utf8Bytes t := by
    have h := congrArg (·[i]?) Proofs.Model.Initialization.map_versionBytes_known_versions
    simp only [List.getElem?_map, List.getElem?_eq_getElem h_i, Option.map_some] at h
    cases hk : Proofs.Model.Initialization.knownTexts[i]? with
    | none => rw [hk, Option.map_none] at h; cases h
    | some t => rw [hk, Option.map_some, Option.some.injEq] at h; exact ⟨t, rfl, h⟩
  rw [hv]
  exact Proofs.Model.Initialization.length_filter_of_getElem?_eq t i hkt

end rmcp.model.ProtocolVersion

namespace rmcp.model.InitializeResult

/-- **`InitializeResult::default()` is `InitializeResult::new(ServerCapabilities::default())`**
(I23, I07; patch-02 test `i17_initialize_result`): the two computations of the translated code
are equal (upstream lines 1591–1601 and 1298–1306: both use `ProtocolVersion::default()`,
`Implementation::from_build_env()`, `None`, `None`). No premise. Placement: top-level composition
(both top-level; `ServerCapabilities::default` is the derived impl), `Specs`. -/
theorem default_eq_new :
    Insts.CoreDefaultDefault.default =
      (do
        let capabilities ← model.capabilities.ServerCapabilities.Insts.CoreDefaultDefault.default
        new capabilities) := by
  simp only [Insts.CoreDefaultDefault.default, new,
    model.ProtocolVersion.Insts.CoreDefaultDefault.default,
    model.capabilities.ServerCapabilities.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, bind_ok]

end rmcp.model.InitializeResult

namespace rmcp.model.InitializeRequestParams

/-- **`InitializeRequestParams::default()` is
`InitializeRequestParams::new(ClientCapabilities::default(), Implementation::default())`** (I24,
I05, I29): the two computations of the translated code are equal (upstream lines 1604–1613,
1250–1257, 1702–1706: both give no meta, `ProtocolVersion::default()`, and
`Implementation::default()` is `from_build_env()`). No premise. Placement: top-level composition
(all three top-level; `ClientCapabilities::default` is the derived impl), `Specs`. -/
theorem default_eq_new :
    Insts.CoreDefaultDefault.default =
      (do
        let capabilities ← model.capabilities.ClientCapabilities.Insts.CoreDefaultDefault.default
        let client_info ← model.Implementation.Insts.CoreDefaultDefault.default
        new capabilities client_info) := by
  simp only [Insts.CoreDefaultDefault.default, new,
    model.ProtocolVersion.Insts.CoreDefaultDefault.default,
    model.capabilities.ClientCapabilities.Insts.CoreDefaultDefault.default,
    model.Implementation.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,
    Proofs.Model.Initialization.from_build_env_eq, bind_ok]

end rmcp.model.InitializeRequestParams

namespace rmcp.model.DiscoverResult

/-- **`set_server_info`, then `server_info`** (I17, I16; patch-02 test
`i17_discover_result_server_info`): reading back the server information just stored gives the
opaque round trip
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info)`, unopened
(upstream lines 1528–1530, 1523–1525, 1497–1506; patched through hunks D1, D2). That it is
`Some(server_info)` is tested in Rust, not stated here (recorded behaviour IR8;
`server_info_with_server_info_of_decode_encode` states it for a value that round-trips). Premise
(KF): the meta of `self`, if present, satisfies `KeysFit` (every key at most `usize::MAX` UTF-8
bytes, met by every Rust map; the inserted key fits; the order of the written map is not stated
by `Inserted`, so the composition takes (KF) instead of the reached-keys premise of
`server_info_spec`). Placement: composition of intermediate functions, `Internal` (patch-17). -/
theorem server_info_set_server_info (self : model.DiscoverResult)
    (server_info : model.Implementation) (h_keys : ∀ m, self.meta = some m → KeysFit m) :
    (do
      let r ← set_server_info self server_info
      DiscoverResult.server_info r) ⦃ (result : Option model.Implementation) =>
      result =
        ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) ⦄ := by
  have h_new := Proofs.Model.Initialization.keysFit_mapInsert_server_info self.meta
    (ExtModel.encodeImplementation server_info) h_keys
  rw [Proofs.Model.Initialization.set_server_info_eq, bind_ok,
    Proofs.Model.Initialization.server_info_eq _ (fun m hm => by cases hm; exact h_new), WP.spec_ok]
  simp only [Option.bind_some, Proofs.Model.Meta.mapLookup_mapInsert, ↓reduceIte]

/-- **`with_server_info`, then `server_info`, for a value that round-trips** (I18, I16; patch-02
test `i17_discover_result_server_info`): if the server information `server_info` itself survives
the opaque serde round trip (premise (RT) `h_rt` on this value only; no round trip is assumed for
other values, `formal/docs/TRUSTED_BASE.md`, "Serde outcomes", decision YD1), reading it back
after `with_server_info` gives `Some(server_info)` (upstream lines 1533–1536, 1528–1530,
1523–1525, 1497–1506; patched through hunks D1, D2; recorded behaviour IR8). (RT) concerns opaque
constants, so no Lean proof can discharge it; it is backed only by the Rust tests
`i17_external_models` and `i17_discover_result_server_info`. Premise (KF): the meta of `self`, if
present, satisfies `KeysFit` (met by every Rust map). Placement: top-level composition
(`with_server_info` is top-level), `Specs` (patch-17). -/
theorem server_info_with_server_info_of_decode_encode (self : model.DiscoverResult)
    (server_info : model.Implementation) (h_keys : ∀ m, self.meta = some m → KeysFit m)
    (h_rt : ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_info) =
      some server_info) :
    (do
      let r ← with_server_info self server_info
      DiscoverResult.server_info r) ⦃ (result : Option model.Implementation) =>
      result = some server_info ⦄ := by
  have h_new := Proofs.Model.Initialization.keysFit_mapInsert_server_info self.meta
    (ExtModel.encodeImplementation server_info) h_keys
  rw [with_server_info, Proofs.Model.Initialization.set_server_info_eq, bind_ok,
    Proofs.Model.Initialization.server_info_eq _ (fun m hm => by cases hm; exact h_new), WP.spec_ok]
  simp only [Option.bind_some, Proofs.Model.Meta.mapLookup_mapInsert, ↓reduceIte, h_rt]

end rmcp.model.DiscoverResult

namespace rmcp.model.ServerPeerInfo

/-- **Discovery round trip: `DiscoverResult::from_server_info`, then
`ServerPeerInfo::from_discover_result`** (I19, I22; patch-02 test
`i17_discover_result_server_info`): the peer information a client builds from the discovery
result of a server configuration has the protocol version the client passes (the configuration's
own version is dropped, IR6), the configuration's capabilities and instructions, the server
information
`ExtModel.decodeImplementationOwned (ExtModel.encodeImplementation server_config.server_info)`
(opaque round trip, unopened; that it is `Some(server_info)` is tested in Rust, not stated, IR8),
and as meta the configuration's meta with the server-information key
set to the encoding (the one-entry map if the configuration had none; `Inserted`) (upstream lines
1539–1561, 1576–1588). `Inserted` determines the entries for a sorted map (every Rust
`BTreeMap`); the entry order of an unsorted map, which exists only in Lean, is not stated. Premise
(KF): the configuration's meta, if present, satisfies `KeysFit` (every key at most `usize::MAX`
UTF-8 bytes, met by every Rust map). Placement: top-level composition, `Specs` (patch-17). -/
theorem from_discover_result_from_server_info
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) (protocol_version : model.ProtocolVersion)
    (h_keys : ∀ m, server_config.meta = some m → KeysFit m) :
    (do
      let d ← model.DiscoverResult.from_server_info supported_versions server_config
      from_discover_result protocol_version d) ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info.protocol_version = protocol_version ∧
      peer_info.capabilities = server_config.capabilities ∧
      peer_info.server_info =
        ExtModel.decodeImplementationOwned
          (ExtModel.encodeImplementation server_config.server_info) ∧
      peer_info.instructions = server_config.instructions ∧
      ∃ m : model.meta.MetaObject, peer_info.meta = some m ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ := by
  have h_new := Proofs.Model.Initialization.keysFit_mapInsert_server_info server_config.meta
    (ExtModel.encodeImplementation server_config.server_info) h_keys
  rw [model.DiscoverResult.from_server_info, Proofs.Model.Initialization.set_server_info_eq,
    bind_ok, from_discover_result, Proofs.Model.Initialization.server_info_eq, bind_ok, WP.spec_ok]
  · refine ⟨rfl, rfl, ?_, rfl, _, rfl, ?_⟩
    · simp only [Option.bind_some, Proofs.Model.Meta.mapLookup_mapInsert, ↓reduceIte]
    cases server_config.meta with
    | none => rfl
    | some old => exact Proofs.Model.Meta.inserted_mapInsert _ _ _
  · intro m hm
    obtain rfl := Option.some.inj hm
    exact h_new

/-- **Discovery round trip for a server information that round-trips** (I19, I22; patch-02 test
`i17_discover_result_server_info`): as `from_discover_result_from_server_info`, and if
`server_config.server_info` itself survives the opaque serde round trip (premise (RT) `h_rt` on this
value only; no round trip is assumed for other values, `formal/docs/TRUSTED_BASE.md`, "Serde
outcomes", decision YD1), the peer information's server information is
`Some(server_config.server_info)` (recorded behaviour IR8; (RT) concerns opaque constants, so no
Lean proof can discharge it; it is backed only by the Rust tests `i17_external_models` and
`i17_discover_result_server_info`): the protocol version the client passes (IR6, IR7), the
configuration's capabilities and instructions, and as meta the configuration's meta with the
server-information key set to the encoding (upstream lines 1539–1561, 1576–1588). `Inserted`
determines the entries for a sorted map (every Rust `BTreeMap`); the entry order of an unsorted map,
which exists only in Lean, is not stated. Premise (KF): the configuration's meta, if present,
satisfies `KeysFit` (met by every Rust map). Placement: top-level composition, `Specs`
(patch-17). -/
theorem from_discover_result_from_server_info_of_decode_encode
    (supported_versions : alloc.vec.Vec model.ProtocolVersion)
    (server_config : model.InitializeResult) (protocol_version : model.ProtocolVersion)
    (h_keys : ∀ m, server_config.meta = some m → KeysFit m)
    (h_rt : ExtModel.decodeImplementationOwned
      (ExtModel.encodeImplementation server_config.server_info) = some server_config.server_info) :
    (do
      let d ← model.DiscoverResult.from_server_info supported_versions server_config
      from_discover_result protocol_version d) ⦃ (peer_info : model.ServerPeerInfo) =>
      peer_info.protocol_version = protocol_version ∧
      peer_info.capabilities = server_config.capabilities ∧
      peer_info.server_info = some server_config.server_info ∧
      peer_info.instructions = server_config.instructions ∧
      ∃ m : model.meta.MetaObject, peer_info.meta = some m ∧
        match server_config.meta with
        | none =>
          m.entries =
            [("io.modelcontextprotocol/serverInfo",
              ExtModel.encodeImplementation server_config.server_info)]
        | some old =>
          Inserted old "io.modelcontextprotocol/serverInfo"
            (ExtModel.encodeImplementation server_config.server_info) m ⦄ := by
  have h_new := Proofs.Model.Initialization.keysFit_mapInsert_server_info server_config.meta
    (ExtModel.encodeImplementation server_config.server_info) h_keys
  rw [model.DiscoverResult.from_server_info, Proofs.Model.Initialization.set_server_info_eq,
    bind_ok, from_discover_result, Proofs.Model.Initialization.server_info_eq, bind_ok, WP.spec_ok]
  · refine ⟨rfl, rfl, ?_, rfl, _, rfl, ?_⟩
    · simp only [Option.bind_some, Proofs.Model.Meta.mapLookup_mapInsert, ↓reduceIte, h_rt]
    cases server_config.meta with
    | none => rfl
    | some old => exact Proofs.Model.Meta.inserted_mapInsert _ _ _
  · intro m hm
    obtain rfl := Option.some.inj hm
    exact h_new

end rmcp.model.ServerPeerInfo
