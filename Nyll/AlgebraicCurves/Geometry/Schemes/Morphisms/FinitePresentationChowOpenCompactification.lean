/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.FgSubalgebraProperFlatPullback
public import Nyll.SchemeTheory.Descent.IsProperFgSubalgebraProperPullbackSnd
public import Mathlib.AlgebraicGeometry.Noetherian

import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic

/-! # Compactification of a finitely presented scheme

Compactify a Noetherian model by Nagata. Pulling its ambient scheme back
gives an open immersion of the original scheme, with no modification.
-/

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

public theorem exists_proper_surjective_open_compactification_of_finitePresentation
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {A : Type u} [CommRing A] [Algebra R A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFinitePresentation f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P)
      (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧
        LocallyOfFinitePresentation q ∧ j ≫ q = π ≫ f := by
  obtain ⟨B, hB, -, X₀, f₀, a, hf₀sep, hf₀qc, hf₀fp, sq⟩ :=
    SeparatedFinitePresentationDescent (A₀ := R) f ∅
  have : Algebra.FiniteType R B := (Subalgebra.fg_iff_finiteType B).mp hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsSeparated f₀ := hf₀sep
  have : QuasiCompact f₀ := hf₀qc
  have : LocallyOfFinitePresentation f₀ := hf₀fp
  obtain ⟨c, _⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f₀
  have : LocallyOfFinitePresentation c.toBase :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let α := Spec.map (CommRingCat.ofHom (algebraMap B A))
  have w : (a ≫ c.immersion) ≫ c.toBase = f ≫ α := by
    rw [Category.assoc, c.immersion_toBase]
    exact sq.w
  let j := pullback.lift (a ≫ c.immersion) f w
  have cart : IsPullback j a (pullback.fst c.toBase α) c.immersion := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback c.toBase α).flip
    rw [pullback.lift_snd, c.immersion_toBase]
    exact sq.flip
  have hj := MorphismProperty.of_isPullback (P := @IsOpenImmersion) cart.flip
    (inferInstanceAs (IsOpenImmersion c.immersion))
  exact ⟨X, _, 𝟙 X, j, pullback.snd c.toBase α, inferInstance, inferInstance, hj,
    inferInstance, inferInstance, (pullback.lift_snd _ _ _).trans (Category.id_comp f).symm⟩

end AlgebraicGeometry
