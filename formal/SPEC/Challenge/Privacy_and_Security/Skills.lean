/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
import Rmcp.Funs
import Defs.Skill

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Defs.Skill
open rmcp.model.skill (SkillResource SkillIntegrityError)

/-- The check of a skill's file, `SkillResource::verify`, accepts bytes exactly when they have the
size and the SHA-256 hash that the entry of the file promises. If the size differs, it reports the
promised and the actual size. If only the hash differs, it reports both hashes. SHA-256 is taken as
given: that different files have different hashes is not proved. That the SDK checks every file is
not part of the claim. This is about a translated copy of the SDK's code with some changes; that the
copy behaves the same is tested, not proved. What holds for every claim, such as what is assumed
about other libraries, is listed in `formal/SPEC/README.md`. -/
theorem Theorems.skill.SkillResource.verify (self : SkillResource) (bytes : Slice U8) :
    rmcp.model.skill.SkillResource.verify self bytes ⦃
      (result : core.result.Result Unit SkillIntegrityError) =>
      match result with
      | .Ok () =>
        bytes.val.length = self.size.val ∧ sha256Digest bytes.val = self.digest
      | .Err (.Size uri expected actual) =>
        bytes.val.length ≠ self.size.val ∧
          uri = self.uri ∧ expected = self.size ∧ actual.val = bytes.val.length
      | .Err (.Digest uri expected actual) =>
        bytes.val.length = self.size.val ∧ sha256Digest bytes.val ≠ self.digest ∧
          uri = self.uri ∧ expected = self.digest ∧ actual = sha256Digest bytes.val ⦄ := sorry
