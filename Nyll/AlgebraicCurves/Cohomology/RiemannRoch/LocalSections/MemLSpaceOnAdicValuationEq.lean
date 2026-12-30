/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.AdicValuationSubLeRiemannGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder

/-! # Membership in a Riemann–Roch space at a fixed valuation -/

public section

namespace AlgebraicCurve

theorem exists_mem_lSpaceOn_adicValuation_eq_of_riemannGenusReachedAt
    {K F : Type*} [Field K] [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F]
    [FiniteDimensional K ↥(AlgebraicCurve.LSpace (0 : AlgebraicCurve.Divisor K F))]
    {γ : ℤ} {D₀ : AlgebraicCurve.Divisor K F} (h : AlgebraicCurve.RiemannGenusReachedAt γ D₀)
    (S : Set (AlgebraicCurve.Place K F)) {v₀ : AlgebraicCurve.Place K F} (hv₀ : v₀ ∉ S)
    (D : AlgebraicCurve.Divisor K F) (v : AlgebraicCurve.Place K F) (hv : v ∈ S) :
    ∃ f : F, f ∈ AlgebraicCurve.lSpaceOn S D ∧ v.adicValuation f = WithZero.exp (D v) := by
  have : Nonempty (Place K F) := ⟨v⟩
  obtain ⟨E, agrees, zero⟩ := exists_omegaSpace_bot_off_place h (D - Finsupp.single v 1) v₀
  let A := E + Finsupp.single v 1
  have mono : E ≤ A := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
  have exactOn (p) (hp : p ∈ S) : A p = D p := by
    unfold A
    rw [add_apply, agrees p (fun eq => hv₀ (eq ▸ hp)), sub_apply,
      sub_add_cancel]
  have strict : ¬ LSpace A ≤ LSpace E := by
    intro inclusion
    have eq : ell A = ell E := congrArg (fun U : Submodule K F => Module.finrank K U)
      (le_antisymm inclusion (lSpace_mono mono))
    have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
    have pos : 0 < v.deg := Module.finrank_pos
    have i := (indexOfSpecialty_eq_of_genusReached h E).2
    have j := (indexOfSpecialty_eq_of_genusReached h A).2
    rw [← finrank_omegaSpace_eq_indexOfSpecialty, zero, finrank_bot] at i
    rw [eq, show A = E + Finsupp.single v 1 from rfl, map_add, Divisor.degree_single, one_mul] at j
    omega
  obtain ⟨f, member, out⟩ := Set.not_subset.mp strict
  have nz : f ≠ 0 := fun eq => out (eq.symm ▸ (LSpace E).zero_mem)
  have sharp := ord_eq_neg_of_mem_lSpace_not_mem_sub_single v member (by
    unfold A
    rw [add_sub_cancel_right]
    exact out)
  refine ⟨f, fun p hp => ?_, ?_⟩
  · rw [← exactOn p hp]
    exact member p
  · rw [v.adicValuation_eq_exp_neg_ord nz, sharp, neg_neg, exactOn v hv]

end AlgebraicCurve
