/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf

/-! # Detecting an isomorphism of the structure sheaf on an affine cover -/

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry

universe u v

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A qcqs morphism whose section maps are isomorphisms on an affine open
cover induces an isomorphism of the structure sheaf with its pushforward. -/
lemma isIso_c_of_isIso_app_affine_cover [QuasiCompact f] [QuasiSeparated f]
    {I : Type v} (U : I → S.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hCover : iSup U = ⊤) (hSections : ∀ i, IsIso (f.app (U i))) :
    IsIso f.c := by
  apply Stacks.AlgebraicGeometry.isIso_c_of_isIso_app_basicOpen f U hU hCover
  intro i r
  have : IsIso (f.app (U i)) := hSections i
  exact Stacks.AlgebraicGeometry.isIso_app_basicOpen f (hU i)
    (f.isCompact_preimage (hU i).isCompact)
    (f.isQuasiSeparated_preimage (hU i).isQuasiSeparated) r

/-- On an affine base it suffices to test global sections. -/
lemma isIso_c_of_isIso_appTop [QuasiCompact f] [QuasiSeparated f]
    [IsAffine S] [IsIso f.appTop] : IsIso f.c :=
  isIso_c_of_isIso_app_affine_cover f (fun _ : Unit => ⊤)
    (fun _ => isAffineOpen_top S) (by simp only [iSup_const]) (fun _ => ‹IsIso f.appTop›)

/-- The isomorphism on global sections restricts to every affine open. -/
lemma isIso_app_of_isIso_appTop [QuasiCompact f] [QuasiSeparated f]
    [IsAffine S] [IsIso f.appTop] {U : S.Opens} (_hU : IsAffineOpen U) :
    IsIso (f.app U) := by
  have : IsIso f.c := isIso_c_of_isIso_appTop f
  exact inferInstanceAs (IsIso (f.c.app (op U)))

end AlgebraicGeometry
