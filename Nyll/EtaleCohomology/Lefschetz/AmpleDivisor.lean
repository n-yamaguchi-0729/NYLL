/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.CurveDegree
public import Nyll.EtaleCohomology.Lefschetz.TensorPower
public import Nyll.SchemeTheory.ProjectiveSpace.AmplePower
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.NonzeroSectionCartier
import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-!
# Nonempty effective representatives of positive ample powers

The natural zero ideal of a nonzero section gives the required divisor.
An empty support would identify the tensor power with the unit, which
ampleness excludes on a positive-dimensional proper variety.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of K)) [IsProper p] {L : X.Modules}

include p

/-- A positive power of an ample line bundle on a positive-dimensional
proper integral variety is represented by a nonempty effective divisor. -/
theorem exists_effectiveCartier_of_isAmple (hdim : 0 < topologicalKrullDim X)
    (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    ∃ (d : ℕ) (D : Scheme.EffectiveCartierDivisor X),
      0 < d ∧ Nonempty (L.tensorPow d ≅ D.val.invModule) ∧
      (D.val.support : Set X).Nonempty := by
  obtain ⟨d, hd, s, hs⟩ := exists_tensorPow_hom_ne_zero_of_isAmple hL ha
  have hI := (hL.tensorPow d).isInvertible_zeroSchemeIdeal_of_ne_zero s hs
  obtain ⟨e, -⟩ := (hL.tensorPow d).exists_iso_invModule_zeroSchemeIdeal s hI
  refine ⟨d, ⟨zeroSchemeIdeal s, hI.isEffectiveCartier⟩, hd, ⟨e⟩, ?_⟩
  change ((zeroSchemeIdeal s).support : Set X).Nonempty
  by_contra hn
  have h : (zeroSchemeIdeal s).support = ⊥ :=
    SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hn)
  have he : zeroSchemeIdeal s = ⊤ := by simpa using h
  apply not_nonempty_tensorPow_iso_unit_of_isAmple p hdim hL ha d hd
  rw [he] at e
  exact ⟨e ≪≫ Scheme.IdealSheafData.topInvModuleIso⟩

variable [IsAlgClosed K] [SmoothOfRelativeDimension 1 p] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K))

/-- On a smooth proper integral curve, ampleness implies nonvanishing
of the rational cycle class for every invertible coefficient prime. -/
theorem rationalInvertibleModuleCycleClass_ne_zero_of_isAmple_curve (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) : rationalInvertibleModuleCycleClass p ℓ hℓ hL ≠ 0 := by
  have hdim : 0 < topologicalKrullDim X := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 p]
    exact_mod_cast zero_lt_one
  obtain ⟨d, D, -, ⟨e⟩, hs⟩ := exists_effectiveCartier_of_isAmple p hdim hL ha
  have h := rationalEffectiveCartierCycleClass_ne_zero_of_curve p ℓ hℓ D hs
  rw [← rationalInvertibleModuleCycleClass_invModule,
    ← rationalInvertibleModuleCycleClass_iso p ℓ hℓ (hL.tensorPow d) _ e,
    rationalInvertibleModuleCycleClass_tensorPow p ℓ hℓ hL d] at h
  exact fun he => h (by rw [he, smul_zero])

end EtaleCohomology.Lefschetz
