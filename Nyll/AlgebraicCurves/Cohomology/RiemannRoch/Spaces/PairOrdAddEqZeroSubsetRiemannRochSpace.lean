/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.SplitIfs
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder

/-! # Two generators without common zeros

Only the supports of the pole bound and of the first section's divisor need
to be inspected. On these places use the leading residue maps restricted to V.
-/

public section

namespace AlgebraicCurve

theorem exists_pair_forall_ord_add_eq_zero_of_subset_riemannRochSpace
    {K F : Type*} [Field K] [Infinite K] [Field F] [Algebra K F]
    [AlgebraicCurve.HasPrincipalDivisors K F]
    (D : AlgebraicCurve.Divisor K F) (V : Submodule K F) [FiniteDimensional K ↥V]
    (hVD : V ≤ AlgebraicCurve.riemannRochSpace D)
    (hbpf : ∀ w : AlgebraicCurve.Place K F, ∃ f ∈ V, f ≠ 0 ∧ w.ord f + D w = 0) :
    ∃ f₁ ∈ V, ∃ f₂ ∈ V, ∀ w : AlgebraicCurve.Place K F,
      (f₁ ≠ 0 ∧ w.ord f₁ + D w = 0) ∨ (f₂ ≠ 0 ∧ w.ord f₂ + D w = 0) := by
  classical
  cases isEmpty_or_nonempty (Place K F) with
  | inl empty =>
    exact ⟨0, V.zero_mem, 0, V.zero_mem, fun w => isEmptyElim w⟩
  | inr places =>
    obtain ⟨a, ha, nz, _⟩ := hbpf places.some
    let S := D.support ∪ (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) a).toFinset
    choose r exactR using section_residue_kernel D
    let residue (w : S) := (r w.val).comp (Submodule.inclusion hVD)
    have test (w : S) (b : V) : b ∈ LinearMap.ker (residue w) ↔
        b.val ∈ LSpace (D - Finsupp.single w.val 1) := by
      unfold residue
      rw [LinearMap.ker_comp, exactR]
      rfl
    have proper (w : S) : LinearMap.ker (residue w) ≠ ⊤ := by
      obtain ⟨z, hz, nz', order⟩ := hbpf w.val
      intro all
      have bound := (test w ⟨z, hz⟩).mp (by rw [all]; exact Submodule.mem_top)
      have low := (mem_lSpace_iff_ord.mp bound).resolve_left nz' w.val
      rw [sub_apply, Finsupp.single_eq_same] at low
      change -(D w.val - 1) ≤ w.val.ord z at low
      omega
    obtain ⟨b, good⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun w => LinearMap.ker (residue w)) proper
    refine ⟨a, ha, b.val, b.property, fun w => ?_⟩
    by_cases h : w ∈ S
    · have out := mt (test ⟨w, h⟩ b).mpr (good ⟨w, h⟩)
      have eq := ord_eq_neg_of_mem_lSpace_not_mem_sub_single w (hVD b.property) out
      exact Or.inr ⟨fun z => out (by rw [z]; exact Submodule.zero_mem _),
        by rw [eq, neg_add_cancel]⟩
    · simp only [S, Finset.mem_union, Finsupp.mem_support_iff, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, not_or, not_not] at h
      exact Or.inl ⟨nz, by rw [h.1, h.2, add_zero]⟩

end AlgebraicCurve
