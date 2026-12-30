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
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero

/-! Killing a space of sections by evaluation at distinct points. -/

public section

namespace AlgebraicCurve

theorem exists_injective_ell_sub_sum_single_eq_zero_of_card_le
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Algebra.EssFiniteType K F]
    (G : Divisor K F) {n : ℕ} (hn : ell G = n)
    (X S : Finset (Place K F)) (hS : ∀ v ∈ S, v.deg = 1)
    (hcard : (X.card : ℤ) + Divisor.degree G + 1 ≤ S.card) :
    ∃ Q : Fin n → Place K F, Function.Injective Q ∧ (∀ l, Q l ∈ S ∧ Q l ∉ X) ∧
      ell (G - ∑ l, Finsupp.single (Q l) 1) = 0 := by
  classical
  have enough : G.degree < ((S \ X).card : ℤ) := by
    have bound := Finset.le_card_sdiff X S
    omega
  obtain ⟨T, inside, size, rank⟩ := RROpens.select_independent_points (S \ X)
    (fun v hv => hS v (Finset.mem_sdiff.mp hv).1) G enough n hn.ge
  let e : Fin n ≃ T := (T.equivFinOfCardEq size).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => Finset.mem_sdiff.mp (inside (e i).property), ?_⟩
  have sum := e.sum_comp (fun v => Finsupp.single v.val (1 : ℤ))
  rw [sum, Finset.sum_coe_sort T (fun v => Finsupp.single v (1 : ℤ))]
  omega

end AlgebraicCurve
