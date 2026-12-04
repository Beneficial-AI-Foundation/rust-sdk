/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Equation lemmas for the compact JSON text of a `serde_json::Value`

Rewrite lemmas about the model `ExtModel.jsonText` of `formal/trusted/Rmcp/FunsExternal.lean`
(section "`model.rs` tool-call API (D01–D11, translation patch 19)"; the text that
`prim::value_to_string` writes): the texts of an array's items are `jsonText` mapped over the
vector's list (`ExtModel.jsonItems_eq_map`), and the text of an array and of an object in terms of
the list of the vector and the entries of the map (`ExtModel.jsonText_array`,
`ExtModel.jsonText_object`). Added with the tool-call API of `model.rs` (D01–D11,
`Proofs/Model/ToolCall.lean`), whose concrete vectors compute the text of a nested value.
-/

open Aeneas Aeneas.Std Result

/-- The texts of the items of a `ListN` are `jsonText` of each item of its list, in order. -/
theorem ExtModel.jsonItems_eq_map {n : Nat} (l : Aeneas.Data.ListN.ListN serde_json.value.Value n) :
    ExtModel.jsonItems l = l.toList.map ExtModel.jsonText := by
  induction l with
  | nil => simp [ExtModel.jsonItems, Aeneas.Data.ListN.ListN.toList]
  | cons v vs ih => simp [ExtModel.jsonItems, Aeneas.Data.ListN.ListN.toList, ih]

/-- The compact text of an array: `[`, the texts of the items of the vector's list separated by
`,`, `]`. -/
theorem ExtModel.jsonText_array (v : alloc.vec.Vec serde_json.value.Value) :
    ExtModel.jsonText (.Array v) = "[" ++ ",".intercalate (v.val.map ExtModel.jsonText) ++ "]" := by
  obtain ⟨⟨n, l, hb⟩⟩ := v
  simp only [ExtModel.jsonText, ExtModel.jsonItems_eq_map]
  rfl

/-- The compact text of an object: `{`, the texts `key:value` of its entries separated by `,`,
`}`. -/
theorem ExtModel.jsonText_object (es : List (String × serde_json.value.Value)) :
    ExtModel.jsonText (.Object ⟨es⟩) = "{" ++ ",".intercalate (ExtModel.jsonMembers es) ++ "}" := by
  rw [ExtModel.jsonText]
