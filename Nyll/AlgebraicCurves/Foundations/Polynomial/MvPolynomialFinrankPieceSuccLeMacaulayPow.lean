/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Finset.Max
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials
public import Nyll.SchemeTheory.RingTheory.Polynomial.FinsuppCardLeMacaulayPowCard

/-! # Counting standard monomials by successive coefficient kernels -/

@[expose] public section

universe u

open MvPolynomial MvPolynomial.Macaulay AlgebraicGeometry.HilbertFunctor
open scoped MonomialOrder


namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed

variable (n : ℕ) (K : Type u) [Field K]
local notation "P" => MvPolynomial (Fin (n + 1)) K
local notation "ExpVec" => Fin (n + 1) →₀ ℕ

private theorem dimension (k : ℕ) (S : Finset ExpVec) (small : S.card ≤ k)
    {E : Type u} [AddCommGroup E] [Module K E] [Module.Finite K E]
    (f : E →ₗ[K] P) (inj : Function.Injective f)
    (pivots : ∀ a, a ∈ S ↔ ∃ x, f x ≠ 0 ∧ MonomialOrder.lex.degree (f x) = a) :
    Module.finrank K E = S.card := by
  classical
  induction k generalizing S E with
  | zero =>
    have empty := Nat.eq_zero_of_le_zero small
    rw [empty, Module.finrank_zero_iff]
    refine (subsingleton_iff_forall_eq 0).mpr fun x => inj ?_
    rw [map_zero]
    by_contra ne
    exact (Nat.not_lt_of_ge small) (Finset.card_pos.mpr ⟨_, (pivots _).mpr ⟨x, ne, rfl⟩⟩)
  | succ k ih =>
    by_cases bound : S.card ≤ k
    · exact ih S bound f inj pivots
    obtain ⟨a, ha, largest⟩ := S.exists_max_image MonomialOrder.lex.toSyn
      (Finset.card_pos.mp (by omega))
    let c := (lcoeff K a).comp f
    have onto : Function.Surjective c := by
      obtain ⟨x, ne, lead⟩ := (pivots a).mp ha
      have nz : c x ≠ 0 := by
        change (f x).coeff a ≠ 0
        rw [← lead]
        exact MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr ne
      intro r
      refine ⟨(r / c x) • x, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ nz]
    have card : (S.erase a).card = k := by rw [Finset.card_erase_of_mem ha]; omega
    have lower : Module.finrank K c.ker = (S.erase a).card := by
      refine ih (S.erase a) card.le (f.comp c.ker.subtype) (inj.comp Subtype.val_injective) ?_
      intro b
      rw [Finset.mem_erase, pivots]
      constructor
      · rintro ⟨diff, x, ne, lead⟩
        have lt : MonomialOrder.lex.toSyn b < MonomialOrder.lex.toSyn a := lt_of_le_of_ne
          (largest b ((pivots b).mpr ⟨x, ne, lead⟩))
          (fun e => diff (MonomialOrder.lex.toSyn.injective e))
        have zero : c x = 0 := MonomialOrder.lex.coeff_eq_zero_of_lt (f := f x) (d := a)
          (by rw [lead]; exact lt)
        exact ⟨⟨x, zero⟩, ne, lead⟩
      · rintro ⟨x, ne, lead⟩
        refine ⟨fun e => ?_, x.val, ne, lead⟩
        have ea : MonomialOrder.lex.degree (f x.val) = a := lead.trans e
        apply (MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr (show f x.val ≠ 0 from ne))
        rw [MonomialOrder.leadingCoeff, ea]
        exact x.property
    have total := c.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, lower] at total
    omega

theorem finrank_homogeneousSubmodule (e : ℕ) :
    Module.finrank K ↥(homogeneousSubmodule (Fin (n + 1)) K e) = (Mon n e).card := by
  classical
  refine dimension n K _ _ le_rfl (homogeneousSubmodule (Fin (n + 1)) K e).subtype
    Subtype.val_injective ?_
  intro a
  rw [mem_Mon]
  constructor
  · intro ha
    refine ⟨⟨monomial a (1 : K), isHomogeneous_monomial _ ha⟩,
      (monomial_eq_zero (s := a)).not.mpr one_ne_zero, ?_⟩
    change MonomialOrder.lex.degree (monomial a (1 : K)) = _
    rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
  · rintro ⟨x, ne, rfl⟩
    exact degree_eq_of_mem_support n K x.property (MonomialOrder.lex.degree_mem_support ne)

/-- Degree-`e` forms in the ideal, as a subspace of all degree-`e` forms. -/
noncomputable def W (J : Ideal P) (e : ℕ) :
    Submodule K ↥(homogeneousSubmodule (Fin (n + 1)) K e) :=
  (J.restrictScalars K).comap (homogeneousSubmodule (Fin (n + 1)) K e).subtype

variable (J : Ideal (MvPolynomial (Fin (n + 1)) K))

private noncomputable def pivots (e : ℕ) : Finset ExpVec := by
  classical
  exact (Mon n e).filter fun a => ∃ x : W n K J e, (x.val.val : P) ≠ 0 ∧
    MonomialOrder.lex.degree x.val.val = a

private noncomputable def standard (e : ℕ) : Finset ExpVec := Mon n e \ pivots n K J e

private theorem count (e : ℕ) : Module.finrank K (piece J e) = (standard n K J e).card := by
  classical
  have dim : Module.finrank K (W n K J e) = (pivots n K J e).card := by
    let f := (homogeneousSubmodule (Fin (n + 1)) K e).subtype.comp (W n K J e).subtype
    refine dimension n K _ (pivots n K J e) le_rfl (E := ↥(W n K J e)) f
      (Subtype.val_injective.comp Subtype.val_injective) ?_
    intro a
    rw [pivots, Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, ne, rfl⟩ := h
    exact (mem_Mon _ _ _).mpr (degree_eq_of_mem_support n K x.val.property
      (MonomialOrder.lex.degree_mem_support ne))
  have eq := Submodule.finrank_quotient_add_finrank (W n K J e)
  rw [dim, finrank_homogeneousSubmodule] at eq
  have sub : pivots n K J e ⊆ Mon n e := Finset.filter_subset _ _
  exact Nat.add_right_cancel (eq.trans (Finset.card_sdiff_add_card_eq_card sub).symm)

private theorem standardDegree (e : ℕ) (a) (ha : a ∈ standard n K J e) : a.degree = e :=
  (mem_Mon n e a).mp (Finset.mem_sdiff.mp ha).1

theorem _root_.MvPolynomial.finrank_piece_succ_le_macaulayPow
    (n d : ℕ) (hd : 1 ≤ d) (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (_hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J) :
    Module.finrank K (piece J (d + 1)) ≤ Nat.macaulayPow d (Module.finrank K (piece J d)) := by
  classical
  rw [count, count]
  refine Finsupp.card_le_macaulayPow_card_of_forall_sub_single_mem n d hd _
    (standardDegree n K J d) _ (standardDegree n K J (d + 1)) ?_
  intro a ha i hi
  have hdeg := standardDegree n K J (d + 1) a ha
  refine Finset.mem_sdiff.mpr ⟨(mem_Mon _ _ _).mpr ?_, fun bad => (Finset.mem_sdiff.mp ha).2 ?_⟩
  · exact Nat.add_right_cancel ((degree_sub_var n i.isLt a hi).trans hdeg)
  · rw [pivots, Finset.mem_filter] at bad ⊢
    obtain ⟨_, x, ne, lead⟩ := bad
    have mem : x.val.val * X i ∈ J := Ideal.mul_mem_right _ _ x.property
    have hom : IsHomogeneous (x.val.val * X i) (d + 1) :=
      IsHomogeneous.mul x.val.property (isHomogeneous_X K i)
    refine ⟨(mem_Mon _ _ _).mpr hdeg, ⟨⟨x.val.val * X i, hom⟩, mem⟩,
      mul_ne_zero ne (X_ne_zero i), ?_⟩
    change MonomialOrder.lex.degree (x.val.val * X i) = a
    rw [MonomialOrder.degree_mul ne (X_ne_zero i), MonomialOrder.degree_X, lead]
    exact sub_var_add_var n i.isLt a hi

end MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed
end AlgebraicCurves.Foundations.Polynomial.Proofs
