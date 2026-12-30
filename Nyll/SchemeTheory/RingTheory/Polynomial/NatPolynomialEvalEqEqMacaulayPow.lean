/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay

/-!
# Polynomiality of maximal Macaulay growth

The leading index translates by one at each step. The remainder follows the
same recursion one degree lower. The resulting diagonal binomial coefficients
are evaluations of shifted rising factorials.
-/

@[expose] public section

section ProofImplementation

open _root_.Nat.Macaulay

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace Nat_exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow

namespace PolyMaxSol

/-- Start at the value `a` in degree `d + 1` and iterate the growth operator. -/
def G (d a : ℕ) : ℕ → ℕ :=
  fun j => match j with
    | .zero => a
    | .succ i => Nat.macaulayPow (d + i + 1) (G d a i)

theorem G_zero (d a : ℕ) : G d a 0 = a := rfl

theorem G_succ (d a j : ℕ) : G d a (j + 1) = Nat.macaulayPow (d + j + 1) (G d a j) := rfl

theorem G_zero_mid : ∀ (d j : ℕ), G d 0 j = 0 := by
  intro d j
  induction j with
  | zero => exact G_zero d 0
  | succ k ih => exact by rw [G_succ, ih, macaulayPow_zero_right]

/-- Lower the degree once, using the zero sequence below degree one. -/
def tail : ℕ → ℕ → ℕ → ℕ :=
  fun d => match d with
    | .zero => fun _ _ => 0
    | .succ i => G i

private theorem digits (d a j : ℕ) :
    top (d + j) (G d a j) = top d a + j ∧
    rem (d + j) (G d a j) = tail d (rem d a) j := by
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    cases d with
    | zero => exact rem_zero_left a
    | succ => rfl
  | succ j previous =>
    change top (d + j + 1) _ = _ ∧ rem (d + j + 1) _ = _
    rw [G_succ, top_macaulayPow, rem_macaulayPow, previous.1, previous.2]
    refine ⟨rfl, ?_⟩
    cases d with
    | zero => exact macaulayPow_zero_right _
    | succ d =>
      change Nat.macaulayPow (d + 1 + j) (G d _ j) = G d _ (j + 1)
      rw [G_succ, show d + 1 + j = d + j + 1 by omega]

theorem top_G (d a : ℕ) : ∀ j : ℕ, top (d + j) (G d a j) = top d a + j :=
  fun j => (digits d a j).1

theorem rem_G : ∀ (d a j : ℕ), rem (d + j) (G d a j) = tail d (rem d a) j :=
  fun d a j => (digits d a j).2

theorem G_eq (d a j : ℕ) : G d a j = (top d a + j).choose (d + j + 1) + tail d (rem d a) j := by
  rw [← top_G, ← rem_G, add_comm _ (rem _ _)]
  exact (rem_add_choose _ _).symm

theorem exists_poly_choose (t d : ℕ) (ht : d ≤ t) :
    ∃ P : Polynomial ℚ, ∀ j : ℕ, (((t + j).choose (d + j + 1) : ℕ) : ℚ) = P.eval (j : ℚ) := by
  by_cases eq : t = d
  · subst t
    exact ⟨0, fun j => by
      rw [Polynomial.eval_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), Nat.cast_zero]⟩
  let k := t - (d + 1)
  let shift : ℕ := t - (k - 1)
  refine ⟨(ascPochhammer ℚ k).comp (Polynomial.C (shift : ℚ) + Polynomial.X) *
    Polynomial.C ((k.factorial : ℚ)⁻¹), fun j => ?_⟩
  have index : (t + j).choose (d + j + 1) = (t + j).choose k := by
    have hk : (t + j) - (d + j + 1) = k := by omega
    exact (Nat.choose_symm (show d + j + 1 ≤ t + j by omega)).symm.trans
      (congrArg (Nat.choose _) hk)
  have offset : t + j - (k - 1) = shift + j := by omega
  rw [index, Nat.cast_choose_eq_ascPochhammer_div ℚ, offset, Nat.cast_add, div_eq_mul_inv,
    Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]

theorem exists_poly_tail_zero (r : ℕ) : ∃ P : Polynomial ℚ, ∀ j : ℕ, ((tail 0 r j : ℕ) : ℚ) =
  P.eval (j : ℚ) :=
  ⟨0, fun _ => by rw [Polynomial.eval_zero]; exact Nat.cast_zero⟩

theorem exists_poly_G : ∀ (d a : ℕ), ∃ P : Polynomial ℚ, ∀ j : ℕ, ((G d a j : ℕ) : ℚ) = P.eval (j :
  ℚ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a
    have lower : ∃ Q : Polynomial ℚ, ∀ j : ℕ, (tail d (rem d a) j : ℚ) = Q.eval (j : ℚ) := by
      cases d with
      | zero => exact exists_poly_tail_zero _
      | succ e => exact ih e (Nat.lt_succ_self e) _
    obtain ⟨Q, hQ⟩ := lower
    obtain ⟨P, hP⟩ := exists_poly_choose _ _ (d_le_top d a)
    exact ⟨P + Q, fun j => by rw [G_eq, Nat.cast_add, hP, hQ, Polynomial.eval_add]⟩

end PolyMaxSol

open PolyMaxSol in
theorem _root_.Nat.exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow
    (H : ℕ → ℕ) (D₀ : ℕ) (hD₀ : 1 ≤ D₀)
    (hH : ∀ e, D₀ ≤ e → H (e + 1) = Nat.macaulayPow e (H e)) :
    ∃ P : Polynomial ℚ, ∀ e, D₀ ≤ e → (H e : ℚ) = P.eval (e : ℚ) := by
  let d := D₀ - 1
  obtain ⟨P, polynomial⟩ := exists_poly_G d (H D₀)
  refine ⟨P.comp (Polynomial.X - Polynomial.C (D₀ : ℚ)), fun e he => ?_⟩
  have orbit : H e = G d (H D₀) (e - D₀) := by
    induction e, he using Nat.le_induction with
    | base => rw [Nat.sub_self, G_zero]
    | succ e he ih =>
      rw [hH e he, ih, show e + 1 - D₀ = e - D₀ + 1 by omega, G_succ,
        show d + (e - D₀) + 1 = e by omega]
  rw [orbit, polynomial, Nat.cast_sub he, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

end Nat_exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
