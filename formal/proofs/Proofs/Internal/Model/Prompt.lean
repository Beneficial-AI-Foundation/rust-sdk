/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Model.Prompt

@[expose] public section

/-!
# Internal spec file for `prompt.rs` (composition with an intermediate function)

The public API of `prompt.rs` that `formal/specs/` states is its **top-level** public functions
only: those that no other verified function calls (`formal/specs/Specs/Model/Prompt.lean`). All
14 targets P01–P14 are top-level; this file holds the one verified prompt-model statement that
mentions an **intermediate public function**: B17 `ContentBlock::text` (`content.rs` lines
280–282, `pub` in upstream rmcp, called by B29 and by P11; its own statements are in
`formal/proofs/Proofs/Internal/Model/Content.lean`).

| ID | Function | Statement | Guarantee | Premises | Class |
|---|---|---|---|---|---|
| P11 = P10 ∘ B17 | `new_text(r, t)` vs `new(r, ContentBlock::text(t))` | `PromptMessage.new_text_eq_new_contentBlock_text` | the same `Result` for every instance and argument | none | internal composition |

Its text, ID, proof and sign-off (spec owner, 2026-11-30, decision PS1) are those of the
signed-off statement; only its place differs. The premise keys, the external models, the
exceptions not covered, the recorded behaviours, the Rust tests, the translated configuration,
line citations and linkage are as stated in `formal/specs/Specs/Model/Prompt.lean` ("Premises",
"External models used", "Not covered", "Bugs and recorded behaviours (decision PS2)", "Rust
tests", "Provenance"). P10 and P11 are translated from the unmodified source (`ORIGINAL`).

## Provenance

*Proofs.* The statement is restated as the theorem
`Theorems.prompt.PromptMessage.new_text_eq_new_contentBlock_text`, proved by
`rmcp.model.prompt.PromptMessage.new_text_eq_new_contentBlock_text` in
`formal/proofs/Proofs/Model/Prompt.lean`, and followed by the assumptions its proof depends on,
checked by `#print axioms` under `#guard_msgs`. The restatement stays in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged.

*External models used:* none beyond the caller's `Into` instance, which the statement quantifies
over. No statement reaches a native-code assumption.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statement; theorem named in full

namespace rmcp.model.prompt.PromptMessage

/-! ## P10–P14: `PromptMessage` (upstream lines 130–244, without `new_image`, `new_audio`) -/

/-- **P11 = P10 after B17**: `PromptMessage::new_text(role, text)` and
`PromptMessage::new(role, ContentBlock::text(text))` (`content.rs` lines 280–282) are the same
`Result`, for every `Into` instance and argument, failures included (line 138). No premise.
Placement: mentions the intermediate B17, `Internal`. -/
theorem _root_.Theorems.prompt.PromptMessage.new_text_eq_new_contentBlock_text {S : Type}
    (coreconvertIntoSStringInst : core.convert.Into S String) (role : model.Role) (text : S) :
    new_text coreconvertIntoSStringInst role text =
      (do
        let b ← model.content.ContentBlock.text coreconvertIntoSStringInst text
        new role b) :=
  rmcp.model.prompt.PromptMessage.new_text_eq_new_contentBlock_text coreconvertIntoSStringInst role
    text

/--
info: 'Theorems.prompt.PromptMessage.new_text_eq_new_contentBlock_text' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.prompt.PromptMessage.new_text_eq_new_contentBlock_text

end rmcp.model.prompt.PromptMessage
