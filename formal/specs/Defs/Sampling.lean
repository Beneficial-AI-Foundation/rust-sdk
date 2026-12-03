/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types
public import Rmcp.FunsExternal

@[expose] public section

/-!
# Definitions for the sampling API statements of `model.rs` (O01–O45)

Signed off by the spec owner (Hoang Le Truong) on 2026-12-03 (decision OS1) together with the
statements; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) for the specification stage
of the sampling API (round 3, after review rounds 1–3), in the draft's section "Definitions", and
moved here unchanged at incorporation. The statements are in `formal/specs/Specs/Model.lean`
(top-level, section "Sampling API (O01–O45)") and `formal/proofs/Proofs/Internal/Model.lean`
(internal); the proofs in `formal/proofs/Proofs/Model/Sampling.lean`.

The vocabulary of `CreateMessageRequestParams::validate` (O34, upstream `7caec76` lines
3312–3380; patched lines 3360–3465, hunks V1 and V2 of translation patch 18) and its helpers
O34a–O34f: the items of a sampling content (`contentItems`), the role rule and the
tool-result-only rule of a message and the first faulty message (`roleError`, `messageError`,
`messagesError`, with the three error texts), the balance pass over the tool-use and tool-result
ids (`toolUseIds`, `takeToolResults`, `collectPending`, with the two error texts
`unmatchedMessage` and `unbalancedMessage`), the expected results (`balanceResult`,
`validateResult`) and the size premises (`MessageFits`, `PendingFits`, `BalanceFits`,
`ValidateFits`). Each docstring cites the Rust lines it follows; the checks are listed in the
Rust order.
-/

open Aeneas Aeneas.Std Result
open rmcp

namespace Defs.Sampling

/-- **The items of a sampling content, in order**: `[item]` for `Single(item)`, the vector's
elements for `Multiple(items)`. What `SamplingContent::iter` yields (upstream lines 2966–2972:
`vec![item]`, resp. `items.iter().collect()`, then `into_iter()`); the same list as
`SamplingContent::into_vec` (M09, lines 2926–2931). -/
def contentItems {T : Type} : model.SamplingContent T → List T
  | .Single item => [item]
  | .Multiple items => items.val

/-- **Is the item a tool use**: `true` exactly for `SamplingMessageContentBlock::ToolUse(_)`
(the pattern of upstream lines 3317 and 3355). -/
def isToolUse : model.SamplingMessageContentBlock → Bool
  | .ToolUse _ => true
  | _ => false

/-- **Is the item a tool result**: `true` exactly for `SamplingMessageContentBlock::ToolResult(_)`
(the `matches!` of upstream lines 3331 and 3335, and the patterns of lines 3320 and 3361). -/
def isToolResult : model.SamplingMessageContentBlock → Bool
  | .ToolResult _ => true
  | _ => false

/-- The error text of a tool use outside an assistant message (upstream line 3318). -/
def toolUseRoleMessage : String := "ToolUse content is only allowed in assistant messages"

/-- The error text of a tool result outside a user message (upstream line 3321). -/
def toolResultRoleMessage : String := "ToolResult content is only allowed in user messages"

/-- The error text of a message that mixes a tool result with other content (upstream lines
3337–3340). -/
def mixedContentMessage : String :=
  "SamplingMessage with tool result content MUST NOT contain other content types"

/-- **The role rule for one item** (upstream lines 3316–3324): a `ToolUse` in a message whose role
is not `Assistant` gives `toolUseRoleMessage`, a `ToolResult` in a message whose role is not
`User` gives `toolResultRoleMessage`, every other item and role nothing. (`Role` has exactly the
two variants `User` and `Assistant`, lines 2857–2863.) -/
def roleError : model.Role → model.SamplingMessageContentBlock → Option String
  | .User, .ToolUse _ => some toolUseRoleMessage
  | .Assistant, .ToolResult _ => some toolResultRoleMessage
  | _, _ => none

/-- **The error of one message**, its checks in the Rust order (upstream lines 3314–3341; patched
`validate_message`, lines 3376–3407):
1. the role rule (`roleError`) on each item, in order: the first item that breaks it gives its
   error (lines 3314–3325);
2. then the tool-result-only rule: if some item is a `ToolResult` and some item is not, the error
   `mixedContentMessage` (lines 3327–3341);
3. otherwise no error.
So a later item's role error wins over the mixing error (OR3). -/
def messageError (msg : model.SamplingMessage) : Option String :=
  match (contentItems msg.content).findSome? (roleError msg.role) with
  | some e => some e
  | none =>
    if (contentItems msg.content).any isToolResult &&
        (contentItems msg.content).any (fun item => !isToolResult item) then
      some mixedContentMessage
    else none

/-- **The error of the first faulty message**, in order (the loop of upstream line 3313; patched
`validate_messages`, lines 3422–3427): `messageError` of the first message that has one; `none`
if no message has one. -/
def messagesError (msgs : List model.SamplingMessage) : Option String :=
  msgs.findSome? messageError

/-- **The tool-use ids of a list of items, in order**: the `id` of each `ToolUse` item, others
skipped (upstream lines 3354–3358: `pending_tool_use_ids.push(tu.id.clone())` for each `ToolUse`;
patched `push_tool_use_ids`, lines 3443–3449). Duplicates are kept. -/
def toolUseIds (items : List model.SamplingMessageContentBlock) : List String :=
  items.filterMap fun
    | .ToolUse tu => some tu.id
    | _ => none

/-- **The tool results of a user message against the pending ids** (upstream lines 3360–3370;
patched `take_tool_result_ids`, lines 3452–3465): the items in order; each `ToolResult` whose
`tool_use_id` is not pending stops the pass with that id (line 3362); one that is pending removes
**every** pending copy of its id (line 3368, `retain(|id| id != &tr.tool_use_id)`, OR1); other
items are skipped. The result is the pending ids at the end, or at the stop, together with the
unmatched id if the pass stopped (`none` otherwise). -/
def takeToolResults (pending : List String) :
    List model.SamplingMessageContentBlock → List String × Option String
  | [] => (pending, none)
  | .ToolResult tr :: rest =>
    if tr.tool_use_id ∈ pending then
      takeToolResults (pending.filter (fun id => !decide (id = tr.tool_use_id))) rest
    else (pending, some tr.tool_use_id)
  | _ :: rest => takeToolResults pending rest

/-- **The balance pass over the messages** (upstream lines 3351–3372; patched `collect_pending`,
lines 3429–3441), from the pending ids `pending`, in message order: an `Assistant` message appends
its tool-use ids (`toolUseIds`, lines 3353–3358); a `User` message takes its tool results
(`takeToolResults`, lines 3359–3370), and an unmatched id stops the pass. The result is the
pending ids at the end, or at the stop, with the unmatched id if the pass stopped. -/
def collectPending (pending : List String) :
    List model.SamplingMessage → List String × Option String
  | [] => (pending, none)
  | msg :: rest =>
    match msg.role with
    | .Assistant => collectPending (pending ++ toolUseIds (contentItems msg.content)) rest
    | .User =>
      match takeToolResults pending (contentItems msg.content) with
      | (pending', none) => collectPending pending' rest
      | (pending', some id) => (pending', some id)

/-- The error text of an unmatched tool result: `format!("ToolResult with toolUseId '{}' has no
matching ToolUse", tr.tool_use_id)` (upstream lines 3363–3366; patched
`prim::unmatched_tool_result_message`, lines 3765–3770), the id inserted verbatim (OR4). -/
def unmatchedMessage (id : String) : String :=
  "ToolResult with toolUseId '" ++ id ++ "' has no matching ToolUse"

/-- The error text of unbalanced tool uses: `format!("ToolUse with id(s) {:?} not balanced with
ToolResult", pending_tool_use_ids)` (upstream lines 3374–3377; patched
`prim::unbalanced_tool_use_message`, lines 3772–3777), the ids in the `Debug` form of a
`Vec<String>` (`ExtModel.stringsDebug`, the trusted model: brackets, `, `, each id quoted and
escaped as `<str as Debug>`; exact for ASCII ids, the same text on Rust 1.96 and the pinned
nightly; for every non-ASCII character, `U+FF9E` and `U+FF9F` included (decision OD2a), through the
opaque `ExtModel.nonAsciiDebugEscaped`; OR4). -/
def unbalancedMessage (ids : List String) : String :=
  "ToolUse with id(s) " ++ ExtModel.stringsDebug ids ++ " not balanced with ToolResult"

/-- **The expected result of `validate_tool_use_result_balance`** (upstream lines 3350–3380;
patched lines 3413–3420), its outcomes in the Rust order: the pass `collectPending` from no
pending id; an unmatched id gives `Err(unmatchedMessage id)` (lines 3362–3367); otherwise an
empty pending list gives `Ok(())` (line 3379), a non-empty one `Err(unbalancedMessage ids)` with
the remaining ids in pending order (lines 3373–3378). -/
def balanceResult (msgs : List model.SamplingMessage) : core.result.Result Unit String :=
  match collectPending [] msgs with
  | (_, some id) => .Err (unmatchedMessage id)
  | ([], none) => .Ok ()
  | (ids, none) => .Err (unbalancedMessage ids)

/-- **The expected result of `CreateMessageRequestParams::validate`** (upstream lines 3312–3348;
patched lines 3360–3367), its checks in the Rust order: the first message error
(`messagesError`: the role rule, then the tool-result-only rule, message by message; lines
3313–3342) gives `Err` of its text; otherwise the balance result (`balanceResult`, line 3345);
`Ok(())` (line 3347) only through it. Reads only the messages (OR5). -/
def validateResult (msgs : List model.SamplingMessage) : core.result.Result Unit String :=
  match messagesError msgs with
  | some e => .Err e
  | none => balanceResult msgs

/-- **A text fits in a Rust `String`**: at most `isize::MAX` UTF-8 bytes
(`ExtModel.maxStringBytes`), the success condition of `ExtModel.growString`, which the models of the
two `prim` texts apply (`growString` panics when the text would exceed `isize::MAX` bytes: an
unmatched id of nearly `isize::MAX` bytes, or balance ids totalling at least about `isize::MAX / 6`
bytes (≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte address space of
`x86_64-unknown-linux-gnu`, since `Debug` escapes a byte into up to 6; Rust's amortized growth may
already panic earlier, which is not modelled). -/
def MessageFits (s : String) : Prop := s.utf8ByteSize ≤ ExtModel.maxStringBytes

/-- **The pending ids fit in a vector during the balance pass** (Lean only): following
`collectPending` from `pending`, each `Assistant` message's pushes leave at most `usize::MAX`
pending ids (the bound of `Vec::push` in the Aeneas library, `maximumSizeExceeded` past it),
until the pass ends or stops at an unmatched id (after which nothing is pushed). Every Rust value
meets it. -/
def PendingFits : List String → List model.SamplingMessage → Prop
  | _, [] => True
  | pending, msg :: rest =>
    match msg.role with
    | .Assistant =>
      pending.length + (toolUseIds (contentItems msg.content)).length ≤ Usize.max ∧
        PendingFits (pending ++ toolUseIds (contentItems msg.content)) rest
    | .User =>
      match takeToolResults pending (contentItems msg.content) with
      | (pending', none) => PendingFits pending' rest
      | (_, some _) => True

/-- **(B) The balance pass fits** (premise of `validate_tool_use_result_balance`): the pending
ids fit (`PendingFits` from no pending id) and the error text of the pass, if any, fits
(`MessageFits`). -/
def BalanceFits (msgs : List model.SamplingMessage) : Prop :=
  PendingFits [] msgs ∧
    match balanceResult msgs with
    | .Err e => MessageFits e
    | .Ok _ => True

/-- **(V) `validate` fits** (premise of `CreateMessageRequestParams::validate`): when no message has
a role or mixing error, the balance pass fits (`BalanceFits`). It fails only for inputs whose error
text would exceed `isize::MAX` bytes (an unmatched id of nearly `isize::MAX` bytes, about `2^63`,
outside the size convention of the models; or balance ids totalling at least about `isize::MAX / 6`
bytes (≈ `2^60.4`) or about `isize::MAX / 4` ids, far beyond the `2^57`-byte address space of
`x86_64-unknown-linux-gnu`). -/
def ValidateFits (msgs : List model.SamplingMessage) : Prop :=
  messagesError msgs = none → BalanceFits msgs

end Defs.Sampling
