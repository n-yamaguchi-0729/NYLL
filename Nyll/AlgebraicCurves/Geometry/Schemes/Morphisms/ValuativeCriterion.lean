/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Valuative Criterion
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace NeronModelInfra

/-- The valuative criterion for a proper morphism, expressed as a unique morphism over the base. -/
theorem existsUnique_schemeHomOver_of_isProper_valuationSubring
    {L : Type u} [Field L] (O : ValuationSubring L)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (s : Spec (CommRingCat.of ↥O) ⟶ Y) (x : Spec (CommRingCat.of L) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom O.subtype) ≫ s) :
    ∃! xt : SchemeHomOver s f, Spec.map (CommRingCat.ofHom O.subtype) ≫ xt.val = x := by
  have hProper :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f := by
    rw [← IsProper.eq_valuativeCriterion]
    infer_instance
  let square : ValuativeCommSq f :=
    { R := ↥O
      K := L
      i₁ := x
      i₂ := s
      commSq := ⟨hx⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (ValuativeCriterion.existence hProper.1.1.1 square).exists_lift
  refine ⟨⟨l, hl₂⟩, hl₁, fun lift hLift => ?_⟩
  apply Subtype.ext
  have : Subsingleton square.commSq.LiftStruct := IsSeparated.valuativeCriterion f square
  exact congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨lift.val, hLift, lift.property⟩ : square.commSq.LiftStruct) ⟨l, hl₁, hl₂⟩)

end NeronModelInfra
