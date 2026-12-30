/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensInjectiveMemEllSubSumSingleAddEqEll

/-! Independent points imposing all but one condition on sections. -/

public section

namespace AlgebraicCurve.RROpens

universe u v w

theorem exists_injective_forall_forall_mem_ell_sub_sum_single_eq_one_of_lt_card
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    {r : ℕ} (hgr : 2 * g ≤ r + 1)
    {N : ℕ} (D : Fin N → Divisor K F) (hdeg : ∀ k, Divisor.degree (D k) = r)
    {ι : Type w} [Fintype ι] (B : ι → Finset (Place K F))
    (hB : ∀ i, ∀ v ∈ B i, v.deg = 1) (hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i'))
    {b : ℕ} (hb1 : 1 ≤ b) (hb : ∀ i, (B i).card ≤ b)
    (hcard : N * r * b ^ (r - g) + (r - g) < Fintype.card ι) :
    ∃ a : Fin (r - g) → ι, Function.Injective a ∧
      ∀ k, ∀ v : Fin (r - g) → Place K F, (∀ j, v j ∈ B (a j)) →
        ell (D k - ∑ j : Fin (r - g), Finsupp.single (v j) 1) = 1 := by
  have dimension (k) : (ell (D k) : ℤ) = (r : ℤ) + 1 - g := by
    rw [ell_of_canonical_formula hRR (D k) (by rw [hdeg]; omega), hdeg]
  obtain ⟨a, injective, drop⟩ :=
    exists_injective_forall_forall_mem_ell_sub_sum_single_add_eq_ell_of_lt_card
      D (r - g) r (fun k => by have := dimension k; omega)
      (fun k => (hdeg k).le) B hB hdisj hb1 hb hcard
  refine ⟨a, injective, fun k v member => ?_⟩
  have := dimension k
  have eq := drop k v member
  omega

end AlgebraicCurve.RROpens
