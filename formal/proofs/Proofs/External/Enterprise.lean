/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.Skill

@[expose] public section

/-!
# Law of the `prim::all_scope_tokens` model (decision EMD6)

The model of `prim::all_scope_tokens` (patch 28, hunk S1; `formal/trusted/Rmcp/FunsExternal.lean`)
uses `ExtModel.isScopeToken`, a restatement on bytes of `is_scope_token` (EM02, `enterprise.rs`
lines 738–743 of upstream `7caec76`), because a model cannot call a translated function. This law
states that the restatement and the translation of `is_scope_token` agree on every input, so the
restatement adds no trust (human decision EMD6, 2026-12-22: proved at the translation stage; signed
off with it, EMD12). Restated in `formal/proofs/Proofs/Internal/External.lean`.

Proof: the closure of `is_scope_token` returns `ExtModel.isScopeTokenByte` of its byte and does not
change its (empty) state, so `Iterator::all` over the bytes computes `List.all`
(`Proofs.External.Skill.exists_sliceIterAll_eq_ok`).
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Proofs.External.Enterprise

/-- The closure of `is_scope_token` (`|b| matches!(b, b'!' | b'#'..=b'[' | b']'..=b'~')`) returns
`ExtModel.isScopeTokenByte` of its byte and keeps its state. -/
theorem is_scope_token_closure_call_mut (b : U8) :
    transport.auth.enterprise.is_scope_token.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut
      () b = ok (ExtModel.isScopeTokenByte b, ()) := by
  unfold transport.auth.enterprise.is_scope_token.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut
  unfold ExtModel.isScopeTokenByte
  split
  · rfl
  · rename_i h
    have h33 : b.val ≠ 33 := by
      intro h'
      apply h
      rw [UScalar.eq_equiv, h']
      rfl
    split_ifs <;> simp_all

/-- **The translated `is_scope_token` (EM02) is `ExtModel.isScopeToken`**: for every `&str`, the
translation of `is_scope_token` (`enterprise.rs` lines 738–743 of upstream `7caec76`) returns
`ok` of the restated predicate on its bytes (non-empty, every byte `!`, `#`–`[` or `]`–`~`). No
premise. Placement: model law. -/
theorem is_scope_token_eq_isScopeToken (s : Str) :
    transport.auth.enterprise.is_scope_token s = ok (ExtModel.isScopeToken s.val) := by
  unfold transport.auth.enterprise.is_scope_token
  simp only [core.str.Str.is_empty, core.str.Str.bytes,
    core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all]
  obtain ⟨n, hn⟩ := Proofs.External.Skill.exists_sliceIterAll_eq_ok
    transport.auth.enterprise.is_scope_token.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool
    ExtModel.isScopeTokenByte () is_scope_token_closure_call_mut s.val
  unfold ExtModel.isScopeToken
  cases h : s.val.isEmpty <;> simp [hn]

end Proofs.External.Enterprise
