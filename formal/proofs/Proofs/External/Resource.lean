/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Proofs.External.String
public import Proofs.External.WP

@[expose] public section

/-!
# Laws and specs of the externals of the `resource.rs` builders (U01–U19)

Spec theorems for the model of `formal/trusted/Rmcp/FunsExternal.lean`, section "`resource.rs`
builders" (no translation patch; every target `ORIGINAL`): `From<&str>` of `String`
(`from_spec`: for the bytes of a string `t`, every Rust `&str`, the result is `t`;
`from_eq_to_owned`: the same function as the `str::to_owned` model; `from_toStr`: the literal
itself, e.g. the `"text/plain"` of U16 `ResourceContents::text`), and the blanket `Into`
instance through which the translation reaches it (`into_toStr`). The model is exact; there is
no `opaque` constant, so no law here is about one.
-/

open Aeneas Aeneas.Std Result
open rmcp ExtModel

namespace Proofs.External.Resource

open Proofs.External.Utf8

/-- `<String as From<&str>>::from` is the `str::to_owned` model (Rust: `s.to_owned()`). -/
theorem alloc.string.String.Insts.CoreConvertFromShared0Str.from_eq_to_owned (s : Str) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from s =
      Str.Insts.AllocBorrowToOwnedString.to_owned s := rfl

/-- **Spec theorem for `<String as From<&str>>::from`**: for the bytes of a string `t` (every
Rust `&str`), `t`. -/
@[step]
theorem alloc.string.String.Insts.CoreConvertFromShared0Str.from_spec (s : Str) (t : String)
    (ht : s.val = utf8 t) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from s
      ⦃ (result : String) => result = t ⦄ := by
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, ht, strOfBytes?_utf8,
    WP.spec_ok]

/-- `<String as From<&str>>::from` of a string literal is the literal. -/
theorem alloc.string.String.Insts.CoreConvertFromShared0Str.from_toStr (s : String)
    (h : s.toByteArray.size ≤ U32.max) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr s h) = ok s := by
  simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, toStr_val,
    strOfBytes?_utf8]

/-- `"…".into()` with the blanket `Into` of `From<&str> for String` (the form of
`"text/plain".into()` in U16) is the literal. -/
theorem into_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str (toStr s h) =
      ok s :=
  alloc.string.String.Insts.CoreConvertFromShared0Str.from_toStr s h

end Proofs.External.Resource
