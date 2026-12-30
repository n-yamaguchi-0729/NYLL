/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Tactic.Ring.RingNF
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitCharts

/-! # Homogeneous equations on normalized affine charts -/

@[expose] public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {n : ℕ} {k : Type u} [Field k] {Z : Scheme.{u}}

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) k

/-- Pull back the polynomial after dividing each coordinate by the chart variable. -/
noncomputable def chartEvaluation (ι : Z ⟶ Proj 𝒜) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →+*
      Z.presheaf.obj (Opposite.op (ι ⁻¹ᵁ (Proj.basicOpen 𝒜 (X i)))) :=
  (Proj.awayToSection 𝒜 (X i) ≫ ι.app (Proj.basicOpen 𝒜 (X i))).hom.comp
    (aeval (ProjSpace.ratio k n i)).toRingHom

/-- Membership of homogeneous forms detected on all standard charts. -/
abbrev ChartCriterion (ι : Z ⟶ Proj 𝒜) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
    F ∈ I ↔ ∀ i : Fin (n + 1), ι.app (Proj.basicOpen 𝒜 (X i))
      (Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
        { deg := d
          num := ⟨F, hF⟩
          den := ⟨X i ^ d, isHomogeneous_X_pow i d⟩
          den_mem := ⟨d, rfl⟩ })) = 0

theorem chartCriterion_iff (ι : Z ⟶ Proj 𝒜) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) :
    ChartCriterion ι I ↔ ∀ d (F : MvPolynomial (Fin (n + 1)) k), F.IsHomogeneous d →
      (F ∈ I ↔ ∀ i, chartEvaluation ι i F = 0) := by
  unfold ChartCriterion
  refine forall_congr' fun d => forall_congr' fun F => forall_congr' fun hF => ?_
  refine iff_congr Iff.rfl (forall_congr' fun i => ?_)
  have eq : aeval (ProjSpace.ratio k n i) F =
      (HomogeneousLocalization.mk
        { deg := d
          num := ⟨F, hF⟩
          den := ⟨X i ^ d, isHomogeneous_X_pow i d⟩
          den_mem := ⟨d, rfl⟩ } : HomogeneousLocalization.Away 𝒜 (X i)) := by
    rw [SchemeTheory.Affine.ProjectiveUnitCharts.aeval_ratio_of_isHomogeneous i F hF]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk]
  rw [← eq]
  exact Iff.rfl

theorem mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero
    (n : ℕ) (k : Type u) [Field k] (Zk : Scheme.{u})
    (ιk : Zk ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (hZ : ChartCriterion ιk I)
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d)
    (hsat : ∀ i, ∃ N : ℕ, X i ^ N * F ∈ I) : F ∈ I := by
  have test := (chartCriterion_iff ιk I).mp hZ
  refine (test d F hF).mpr fun i => ?_
  obtain ⟨r, hr⟩ := hsat i
  have unit : chartEvaluation ιk i (X i) = 1 := by
    change (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) k) (X i) ≫
      ιk.app (Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) k) (X i))).hom
      (aeval (ProjSpace.ratio k n i) (X i)) = 1
    rw [aeval_X, ProjSpace.ratio_self, map_one]
  have vanish := (test (r + d) _ ((isHomogeneous_X_pow i r).mul hF)).mp hr i
  rwa [map_mul, map_pow, unit, one_pow, one_mul] at vanish

end AlgebraicGeometry.HilbertFunctor
