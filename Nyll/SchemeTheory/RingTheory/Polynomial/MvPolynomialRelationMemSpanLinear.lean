/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialMemSpanLinearMulMem

/-!
# Lifting homogeneous syzygies

The shared lifting step removes one degree and leaves a linear combination
of actual syzygies. Evaluation at the given generators shows that the
lower-degree vector is again a syzygy.
-/

@[expose] public section

universe u

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace MvPolynomial_relation_mem_span_of_linear_of_forall_relation_modulo_mem_span

namespace GotzRegC

open MvPolynomial
open MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span.GotzRegB

variable {K : Type u} [Field K] {n : ℕ}

/-- The linear map sending a coefficient family to its combination of the chosen polynomials. -/
noncomputable def ev {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) :
    (Fin g → MvPolynomial (Fin (n + 1)) K) →ₗ[MvPolynomial (Fin (n + 1)) K] MvPolynomial (Fin (n +
      1)) K :=
  Fintype.linearCombination _ F

theorem ev_apply {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) (v : Fin g → MvPolynomial (Fin
  (n + 1)) K) :
    ev F v = ∑ i, v i * F i := rfl

theorem ev_eq_zero_of_mem_span {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    {v : Fin g → MvPolynomial (Fin (n + 1)) K}
    (hv : v ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l
        i * F i = 0}) :
    ∑ i, v i * F i = 0 := by
  exact lowRelations_zero F hv

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}}) :
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i,
          l i * F i = 0} := by
  intro d
  induction d with
  | zero =>
    intro c hc rel
    exact Submodule.subset_span ⟨⟨0, Nat.zero_le _, hc⟩, rel⟩
  | succ d ih =>
    intro c hc rel
    have span := hrel _ c hc (by rw [rel]; exact Ideal.zero_mem _)
    by_cases zero : ℓ = 0
    · simpa only [Ideal.span_singleton_eq_bot.mpr zero, Ideal.mem_bot] using span
    obtain ⟨v, degree, correction⟩ := lift_relation F ℓ hF hℓ zero hcol hc span
    have diff : ev F (c - ℓ • v) = 0 := lowRelations_zero F correction
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, ev_apply F c, rel] at diff
    have lower : ev F v = 0 := (mul_eq_zero.mp diff.symm).resolve_left zero
    have lower_mem : v ∈ lowRelations F := ih v degree lower
    have sum := (lowRelations F).add_mem correction ((lowRelations F).smul_mem ℓ lower_mem)
    rw [sub_add_cancel] at sum
    exact sum

end GotzRegC

open MvPolynomial in
theorem _root_.MvPolynomial.relation_mem_span_of_linear_of_forall_relation_modulo_mem_span
    (n m g : ℕ) (K : Type u) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} :=
  GotzRegC.main m g F hF ℓ hℓ hcol hrel d c hc hcF
end MvPolynomial_relation_mem_span_of_linear_of_forall_relation_modulo_mem_span
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
