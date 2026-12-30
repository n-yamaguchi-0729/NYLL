/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.IntegerStage
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleModel

/-!
# A polarized ambient model over a finite field

For the weight comparison one needs an ample class fixed up to the degree
of Frobenius. A high power of the given polarization supplies such a class.
The cohomological comparison only uses ampleness after scalar extension.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothPencil

open Scheme.Modules

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- A smooth proper polarized variety over the algebraic closure of a finite
field has a proper finite field model carrying an ample invertible module. -/
theorem exists_ample_finite_stage (k : Type u) [Field k] [Finite k] [Algebra k K]
    [IsAlgClosure k K] (p : X ⟶ Spec (.of K)) [IsProper p] (m : ℕ)
    [SmoothOfRelativeDimension m p] {L : X.Modules} (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ (U : Scheme.{u}) (f : U ⟶ Spec (.of l)) (x : X ⟶ U)
        (M : U.Modules) (hM : IsInvertible M), IsProper f ∧
        IsPullback x p f (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
        @IsAmple U M hM.stacksLine := by
  have hone : IsUnit ((1 : ℕ) : K) := by rw [Nat.cast_one]; exact isUnit_one
  obtain ⟨d, -, h⟩ := exists_ample_model_of_isAmple p m hL ha hone
  obtain ⟨T, hT, -, V, g, b, M, hM, hg, -, sb, hA, -⟩ := h d le_rfl
  obtain ⟨l, hl, hlK, hf, hc, a, he⟩ := exists_finite_factorization k T hT
  let r := Spec.map (CommRingCat.ofHom (algebraMap l K))
  have sq : IsPullback b p g (r ≫ a) := he.symm ▸ sb
  have st := IsPullback.of_hasPullback g a
  have : IsAffineHom (Limits.pullback.fst g a) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) st.flip inferInstance
  exact ⟨l, hl, hlK, hf, hc, _, Limits.pullback.snd g a, st.lift b (p ≫ r)
      (by rw [sq.w, Category.assoc]), _, hM.pullback (Limits.pullback.fst g a),
    inferInstance, sq.of_right' st,
    hM.isAmple_pullback_of_isAffineHom hA (Limits.pullback.fst g a)⟩

end AlgebraicGeometry.SmoothPencil
