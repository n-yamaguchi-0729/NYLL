/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! # Linear nonzerodivisors for saturated homogeneous ideals -/

@[expose] public section

open MvPolynomial

universe u

/-- On a line directed by a vector outside a subspace there is at most one
parameter at which the line meets the subspace. -/
private theorem avoidSubspaces {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (U : ι → Submodule K V) (s : Finset ι) (proper : ∀ i ∈ s, ∃ v, v ∉ U i) :
    ∃ v, ∀ i ∈ s, v ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | insert i s _ ih =>
    obtain ⟨v, good⟩ := ih (fun j hj => proper j (Finset.mem_insert_of_mem hj))
    by_cases hv : v ∈ U i
    · obtain ⟨w, hw⟩ := proper i (Finset.mem_insert_self _ _)
      let bad (j : ι) := {t : K | w + t • v ∈ U j}
      have finite : (⋃ j ∈ (s : Set ι), bad j).Finite := by
        apply s.finite_toSet.biUnion
        intro j hj
        apply Set.Subsingleton.finite
        intro t ht r hr
        by_contra ne
        have diff : (t - r) • v ∈ U j := by
          rw [sub_smul]
          simpa only [add_sub_add_left_eq_sub] using
            (U j).sub_mem (show w + t • v ∈ U j from ht) (show w + r • v ∈ U j from hr)
        have back := (U j).smul_mem (t - r)⁻¹ diff
        rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at back
        exact good j hj back
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset finite.toFinset
      refine ⟨w + t • v, fun j hj h => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | old
      · have diff := (U j).sub_mem h ((U j).smul_mem t hv)
        rw [add_sub_cancel_right] at diff
        exact hw diff
      · exact ht (finite.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨j, old, h⟩))
    · refine ⟨v, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact hv
      · exact good j old

theorem MvPolynomial.exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem
    (n : ℕ) (K : Type u) [Field K] [Infinite K] (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ p ∈ I, ∀ i : ℕ, homogeneousComponent i p ∈ I)
    (hsat : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∀ i : Fin (n + 1), ∃ N : ℕ, MvPolynomial.X i ^ N * F ∈ I) → F ∈ I) :
    ∃ a : Fin (n + 1) → K, ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d →
      (∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i) * F ∈ I → F ∈ I := by
  classical
  let R := MvPolynomial (Fin (n + 1)) K
  have : IsNoetherianRing R := MvPolynomial.isNoetherianRing
  let forms : (Fin (n + 1) → K) →ₗ[K] R :=
    ∑ i : Fin (n + 1), (LinearMap.proj i).smulRight (X i)
  have single (i : Fin (n + 1)) : forms (Pi.single i 1) = X i := by
    simp only [forms, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let spaces (P : Ideal R) := Submodule.comap forms (P.restrictScalars K)
  have finite := associatedPrimes.finite R (R ⧸ I)
  have proper (P : Ideal R) (hp : P ∈ finite.toFinset) : ∃ v, v ∉ spaces P := by
    obtain ⟨prime, q, ann⟩ := isAssociatedPrime_iff.mp (finite.mem_toFinset.mp hp)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    by_contra all
    have killed (i : Fin (n + 1)) : p * X i ∈ I := by
      have h : forms (Pi.single i 1) ∈ P := of_not_not fun h => all ⟨_, h⟩
      rw [single, ann] at h
      have eq := (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp h)
      change Ideal.Quotient.mk I (X i * p) = 0 at eq
      rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm] at eq
      exact eq
    have inside : p ∈ I := by
      rw [← sum_homogeneousComponent p]
      apply I.sum_mem
      intro d _
      apply hsat d _ (homogeneousComponent_isHomogeneous d p)
      intro i
      refine ⟨1, ?_⟩
      rw [pow_one, mul_comm,
        ← homogeneousComponent_mul_of_isHomogeneous_right (isHomogeneous_X K i)]
      exact hI _ (killed i) _
    apply prime.one_notMem
    rw [ann, Ideal.Quotient.eq_zero_iff_mem.mpr inside]
    exact Submodule.mem_colon_singleton.mpr (by rw [smul_zero]; exact zero_mem _)
  obtain ⟨a, outside⟩ := avoidSubspaces spaces finite.toFinset proper
  refine ⟨a, fun _ F _ product => ?_⟩
  by_contra nonzero
  have killed : forms a • Ideal.Quotient.mk I F = 0 := by
    change Ideal.Quotient.mk I (forms a * F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have eq : forms a = ∑ i, C (a i) * X i := by
      simp only [forms, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      exact Finset.sum_congr rfl fun i _ => MvPolynomial.smul_eq_C_mul _ _
    rw [eq]
    exact product
  have bad : forms a ∈ ⋃ P ∈ associatedPrimes R (R ⧸ I), (P : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors R (R ⧸ I)]
    exact ⟨Ideal.Quotient.mk I F, mt Ideal.Quotient.eq_zero_iff_mem.mp nonzero, killed⟩
  obtain ⟨P, hp, member⟩ := Set.mem_iUnion₂.mp bad
  exact outside P (finite.mem_toFinset.mpr hp) member
