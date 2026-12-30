/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-!
# Flatness of relative Picard multiplication
-/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

universe u

/-- Multiplication on a represented relative Picard group with flat structure morphism is flat. -/
theorem RepresentsRelSubPic.flat_mul_fst_snd
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D) [Flat D.toBase] :
    Flat (h.relativeGroupLaw.mul (pullback.fst D.toBase D.toBase ≫ D.toBase)
      ⟨pullback.fst D.toBase D.toBase, rfl⟩
      ⟨pullback.snd D.toBase D.toBase, pullback.condition.symm⟩).val :=
  MorphismProperty.of_isPullback (P := @Flat) h.relativeGroupLaw.isPullback_mul_fst.flip
    (inferInstance : Flat D.toBase)

end AlgebraicGeometry.RelPicard
