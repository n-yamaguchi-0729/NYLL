/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialSkewEqSumMulX
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.Choose
import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous

/-!
# Linear relations among generators of a homogeneous component

Remove one variable from every coefficient and lift the resulting Koszul
relation. An upper triangular array and its transpose give alternating
corrections without dividing by two.
-/

@[expose] public section

universe u v

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span

namespace GotzRegD

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type u} [Field L] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) L

theorem exists_eq_sum_X_mul (k : ℕ) (g : MvPolynomial (Fin (n + 1)) L) (hg : g.IsHomogeneous (k +
  1)) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) L, (∀ i, (q i).IsHomogeneous k) ∧ g = ∑ i, X i *
      q i := by
  have member : g ∈ idealOfVars (Fin (n + 1)) L := by
    rw [← pow_one (idealOfVars _ _), mem_pow_idealOfVars_iff']
    intro x hx
    exact hg.coeff_eq_zero (by omega)
  change g ∈ Ideal.span (Set.range (X : Fin (n + 1) → P)) at member
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp member
  refine ⟨fun i => homogeneousComponent k (v i),
    fun _ => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have proj : homogeneousComponent (1 + k) g = g := by
    rw [Nat.add_comm 1 k,
      homogeneousComponent_of_mem (show g ∈ homogeneousSubmodule _ L (k + 1) from hg),
      ite_eq_left rfl]
  refine proj.symm.trans ?_
  rw [← hv, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (homogeneousComponent_mul_of_isHomogeneous_right (isHomogeneous_X L i) (v i) k).trans
      (mul_comm _ _)

theorem exists_eq_sum_mul_of_span {N q : ℕ} (u : Fin N → MvPolynomial (Fin (n + 1)) L)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) L, w.IsHomogeneous q → w ∈ Submodule.span L
      (Set.range u)) :
    ∀ (p : ℕ) (w : MvPolynomial (Fin (n + 1)) L), w.IsHomogeneous (q + p) →
      ∃ d : Fin N → MvPolynomial (Fin (n + 1)) L, (∀ j, (d j).IsHomogeneous p) ∧ w = ∑ j, d j * u j
    := by
  let E := Fintype.linearCombination P u
  intro p
  induction p with
  | zero =>
    intro w hw
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan w hw)
    refine ⟨fun j => C (b j), fun _ => isHomogeneous_C _ _, ?_⟩
    simpa only [smul_eq_C_mul] using hb.symm
  | succ p ih =>
    intro w hw
    obtain ⟨v, hv, eq⟩ := exists_eq_sum_X_mul (q + p) w hw
    choose b degree rep using fun i => ih (v i) (hv i)
    refine ⟨∑ i, (X i : P) • b i, fun j => ?_, ?_⟩
    · rw [Finset.sum_apply]
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      rw [add_comm p]
      exact (isHomogeneous_X L i).mul (degree i j)
    · change w = E (∑ i, (X i : P) • b i)
      rw [eq, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, smul_eq_mul]
        exact congrArg (X i * ·) (rep i)

theorem sum_sum_eq_zero_of_alternating {M : Type v} [AddCommGroup M] {N : ℕ} (f : Fin N → Fin N → M)
    (hskew : ∀ ν μ, f ν μ = -f μ ν) (hdiag : ∀ ν, f ν ν = 0) : ∑ ν, ∑ μ, f ν μ = 0 := by
  have cancel (s : Finset (Fin N)) : ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact Finset.sum_empty
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, hdiag, zero_add, Finset.sum_add_distrib, ih, add_zero]
      have flip : (∑ j ∈ s, f i j) = -(∑ j ∈ s, f j i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => hskew i j
      rw [flip, neg_add_cancel]
  exact cancel _

private theorem skew_correction {g m e : ℕ} (F : Fin g → P)
    (hspan : ∀ w : P, w.IsHomogeneous m → w ∈ Submodule.span L (Set.range F))
    (v : Fin (n + 1) → P) (degree : ∀ i, (v i).IsHomogeneous (1 + (m + e)))
    (rel : ∑ i, v i * X i = 0) :
    ∃ A : Fin (n + 1) → Fin (n + 1) → Fin g → P,
      (∀ i j k, (A i j k).IsHomogeneous e) ∧
      (∀ i j, A i j = -A j i) ∧ (∀ i, A i i = 0) ∧
      ∀ i, v i = ∑ j, X j * Fintype.linearCombination P F (A i j) := by
  obtain ⟨D, skew, diag, rep⟩ := MvPolynomial.exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero L v rel
  let B := fun i j => if i < j then homogeneousComponent (m + e) (D i j) else 0
  have hom (i j) : (B i j).IsHomogeneous (m + e) := by
    by_cases h : i < j
    · simp only [B, ite_eq_left h]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [B, ite_eq_right h]
      exact isHomogeneous_zero _ _ _
  choose b hb eval using fun i j => exists_eq_sum_mul_of_span F hspan e (B i j) (hom i j)
  refine ⟨fun i j => b i j - b j i, fun i j k => (hb i j k).sub (hb j i k),
    fun i j => (neg_sub _ _).symm, fun i => sub_self _, ?_⟩
  intro i
  have fixed : homogeneousComponent (1 + (m + e)) (v i) = v i := by
    rw [homogeneousComponent_of_mem (show v i ∈ homogeneousSubmodule _ L _ from degree i),
      ite_eq_left rfl]
  refine fixed.symm.trans ?_
  rw [rep, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have split : B i j - B j i = homogeneousComponent (m + e) (D i j) := by
    rcases lt_trichotomy i j with lt | rfl | gt
    · simp only [B, ite_eq_left lt, ite_eq_right lt.asymm, sub_zero]
    · rw [sub_self, diag, map_zero]
    · rw [skew i j, map_neg]
      simp only [B, ite_eq_left gt, ite_eq_right gt.asymm, zero_sub]
  have evaluates (x y) : Fintype.linearCombination P F (b x y) = B x y := (eval x y).symm
  rw [homogeneousComponent_mul_of_isHomogeneous_right (isHomogeneous_X L j),
    map_sub, evaluates, evaluates, split, mul_comm]

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) L) (hF : ∀ i, (F i).IsHomogeneous m)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) L, w.IsHomogeneous m → w ∈ Submodule.span L
      (Set.range F)) :
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) L), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) L)
        {l : Fin g → MvPolynomial (Fin (n + 1)) L | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i,
          l i * F i = 0} := by
  classical
  let E := Fintype.linearCombination P F
  intro d
  induction d with
  | zero => exact fun c hc rel => Submodule.subset_span ⟨⟨0, Nat.zero_le _, hc⟩, rel⟩
  | succ d ih =>
    intro c hc rel
    cases d with
    | zero => exact Submodule.subset_span ⟨⟨1, le_rfl, hc⟩, rel⟩
    | succ e =>
      choose a ha split using fun j => exists_eq_sum_X_mul (e + 1) (c j) (hc j)
      let b := fun i j => a j i
      have decomp : c = ∑ i, (X i : P) • b i := by
        funext j
        rw [Finset.sum_apply]
        exact split j
      have deg (i) : (E (b i)).IsHomogeneous (1 + (m + e)) := by
        change (∑ j, b i j * F j).IsHomogeneous _
        rw [show 1 + (m + e) = (e + 1) + m by omega]
        exact IsHomogeneous.sum _ _ _ fun j _ => (ha j i).mul (hF j)
      have relation : ∑ i, E (b i) * X i = 0 := by
        have zero : E c = 0 := rel
        rw [decomp, map_sum] at zero
        refine Eq.trans ?_ zero
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      obtain ⟨A, hA, skew, diag, rows⟩ :=
        skew_correction F hspan (fun i => E (b i)) deg relation
      let correction := fun i => ∑ j, (X j : P) • A i j
      have vanishes : ∑ i, (X i : P) • correction i = 0 := by
        simp only [correction, Finset.smul_sum]
        apply sum_sum_eq_zero_of_alternating
          (fun i j => (X i : P) • (X j : P) • A i j)
        · intro i j
          rw [skew i j, smul_neg, smul_neg, smul_comm (X i)]
        · intro i
          rw [diag, smul_zero, smul_zero]
      have adjusted : c = ∑ i, (X i : P) • (b i - correction i) := by
        simp only [smul_sub, Finset.sum_sub_distrib, vanishes, sub_zero, decomp]
      rw [adjusted]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply ih
      · intro k
        rw [Pi.sub_apply]
        apply (ha k i).sub
        dsimp only [correction]
        rw [Finset.sum_apply, add_comm e]
        exact IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X L j).mul (hA i j k)
      · change E (b i - correction i) = 0
        rw [map_sub, sub_eq_zero]
        refine (rows i).trans ?_
        dsimp only [correction]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

end GotzRegD

open MvPolynomial in
theorem _root_.MvPolynomial.relation_mem_span_of_forall_isHomogeneous_mem_span
    (n m g : ℕ) (K : Type u) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) K, w.IsHomogeneous m → w ∈ Submodule.span K
      (Set.range F))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} :=
  GotzRegD.main m g F hF hspan d c hc hcF
end MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
