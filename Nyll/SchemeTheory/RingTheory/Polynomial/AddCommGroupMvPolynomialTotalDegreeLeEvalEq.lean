/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous
import Nyll.SchemeTheory.RingTheory.Polynomial.FwdDiffIterSuccEqZeroIffPolynomialNatDegreeLe
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Choose

/-!
# Polynomial functions on integral affine lines

Build a polynomial in a new coordinate from successive differences of
polynomials in the other coordinates. To test total degree, restrict to
lines through the origin and extract one coefficient at a time.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.PolynomialAdditiveInterpolation

open MvPolynomial Finset

namespace P2mPolyLines

variable {R : Type*}

section Lines

variable [Field R]
variable {M : Type*} [AddCommGroup M]

/-- Integral lines admit polynomial parametrizations with a uniform degree bound. -/
def LinePoly (f : M → R) (d : ℕ) : Prop :=
  ∀ x y : M, ∃ p : Polynomial R, p.natDegree ≤ d ∧ ∀ n : ℤ, f (n • x + y) = p.eval (n : R)

theorem LinePoly.shift {f : M → R} {d : ℕ} (hf : LinePoly f d) (a : M) :
    LinePoly (fun y => f (a + y)) d := by
  exact fun x y => by
    have line := hf x (a + y)
    simpa only [add_left_comm a] using line

variable [CharZero R]

open _root_.AlgebraicCurves.Foundations.Polynomial.Proofs
open fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le.P2mNewton

omit [CharZero R] in
private theorem eval_difference {ι : Type*} (Q : ℤ → MvPolynomial ι R) (c : ι → R)
    (g : ℤ → R) (eq : ∀ z, eval c (Q z) = g z) (k : ℕ) (n : ℤ) :
    eval c ((fwdDiff (1 : ℤ))^[k] Q n) = (fwdDiff (1 : ℤ))^[k] g n := by
  induction k generalizing n with
  | zero => exact eq n
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change eval c ((fwdDiff (1 : ℤ))^[k] Q (n + 1) - (fwdDiff (1 : ℤ))^[k] Q n) = _
    rw [map_sub, ih, ih]
    rfl

private theorem expand_line (g : ℤ → R) {d : ℕ} (p : Polynomial R) (bound : p.natDegree ≤ d)
    (rep : ∀ n : ℤ, g n = p.eval (n : R)) (z : ℤ) :
    g z = ∑ k ∈ range (d + 1), (fwdDiff (1 : ℤ))^[k] g 0 *
      (binom k : Polynomial R).eval (z : R) := by
  have hz := iter_eq_zero_of_polynomial p bound rep
  have val := eq_newton_eval hz z 0
  rw [Nat.cast_zero, add_zero, newton_eq_newton hz z 0, newton, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Int.cast_zero, sub_zero,
    Polynomial.eval_finsetSum] at val
  exact val.trans (sum_congr rfl fun k _ => by rw [Polynomial.eval_smul, smul_eq_mul])

theorem exists_mvPolynomial_fin (d : ℕ) :
    ∀ (m : ℕ) (f : M → R), LinePoly f d → ∀ e : Fin m → M,
      ∃ P : MvPolynomial (Fin m) R, ∀ c : Fin m → ℤ,
        eval (fun i => (c i : R)) P = f (∑ i, c i • e i) := by
  intro m
  induction m with
  | zero =>
    intro f _ _
    exact ⟨C (f 0), fun c => by simp only [eval_C, Finset.univ_eq_empty, sum_empty]⟩
  | succ m ih =>
    intro f hf e
    classical
    let tail := fun i : Fin m => e i.succ
    choose Q hQ using fun j : ℤ => ih _ (hf.shift (j • e 0)) tail
    refine ⟨∑ k ∈ range (d + 1),
      rename Fin.succ ((fwdDiff (1 : ℤ))^[k] Q 0) *
        (binom k : Polynomial R).toMvPolynomial 0, fun c => ?_⟩
    let y := ∑ i : Fin m, c i.succ • tail i
    let g := fun j : ℤ => f (j • e 0 + y)
    obtain ⟨p, bound, rep⟩ := hf (e 0) y
    rw [map_sum, Fin.sum_univ_succ]
    refine Eq.trans ?_ (expand_line g p bound rep (c 0)).symm
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, eval_rename, eval_toMvPolynomial]
    exact congrArg (· * (binom k : Polynomial R).eval (c 0 : R))
      (eval_difference Q (fun i => (c i.succ : R)) g
        (fun j => hQ j (fun i => c i.succ)) k 0)

private theorem radial {ι : Type*} [Finite ι] (P : MvPolynomial ι R) (c : ι → ℤ)
    (p : Polynomial R)
    (h : ∀ n : ℤ, eval (fun i => ((n * c i : ℤ) : R)) P = p.eval (n : R))
    (k : ℕ) (hk : k < P.totalDegree + 1) :
    eval (fun i => (c i : R)) (homogeneousComponent k P) = p.coeff k := by
  classical
  let := Fintype.ofFinite ι
  let v := fun i => (c i : R)
  let term := fun j => Polynomial.X ^ j * Polynomial.C (eval v (homogeneousComponent j P))
  have expansion : (∑ j ∈ range (P.totalDegree + 1), term j) = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := (Int.cast : ℤ → R)) Int.cast_injective ?_
    intro n
    change Polynomial.eval (n : R) (∑ j ∈ range (P.totalDegree + 1), term j) = p.eval (n : R)
    rw [← h n, Polynomial.eval_finsetSum]
    have scale : (fun i => ((n * c i : ℤ) : R)) = (n : R) • v :=
      funext fun i => Int.cast_mul n (c i)
    rw [scale]
    refine Eq.trans ?_ (congrArg (eval ((n : R) • v)) (sum_homogeneousComponent P))
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [(homogeneousComponent_isHomogeneous j P).eval_smul]
    simp only [term, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [← expansion, Polynomial.finsetSum_coeff, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · dsimp only [term]
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    dsimp only [term]
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_right hj.symm]

theorem exists_mvPolynomial_totalDegree_le {ι : Type*} [Fintype ι] (f : M → R) (d : ℕ)
    (hf : LinePoly f d) (e : ι → M) (P : MvPolynomial ι R)
    (hP : ∀ c : ι → ℤ, eval (fun i => (c i : R)) P = f (∑ i, c i • e i)) :
    ∃ P' : MvPolynomial ι R, P'.totalDegree ≤ d ∧
      ∀ c : ι → ℤ, eval (fun i => (c i : R)) P' = f (∑ i, c i • e i) := by
  classical
  refine ⟨P, ?_, hP⟩
  rw [← sum_homogeneousComponent P]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rcases le_or_gt k d with le | gt
  · exact (homogeneousComponent_isHomogeneous k P).totalDegree_le.trans le
  have zero : homogeneousComponent k P = 0 := by
    apply MvPolynomial.ext_of_eval_intCast_eq
    intro c
    obtain ⟨p, bound, line⟩ := hf (∑ i, c i • e i) 0
    rw [map_zero, ← Polynomial.coeff_eq_zero_of_natDegree_lt (bound.trans_lt gt)]
    refine radial P c p ?_ k (mem_range.mp hk)
    intro n
    rw [hP (fun i => n * c i), ← line, add_zero, Finset.smul_sum]
    apply congrArg f
    exact sum_congr rfl fun i _ => (smul_smul n (c i) (e i)).symm
  rw [zero, totalDegree_zero]
  exact Nat.zero_le _

theorem exists_mvPolynomial_totalDegree_le_of_linePoly {ι : Type*} [Fintype ι] (f : M → R) (d : ℕ)
    (hf : LinePoly f d) (e : ι → M) :
    ∃ P : MvPolynomial ι R, P.totalDegree ≤ d ∧
      ∀ c : ι → ℤ, eval (fun i => (c i : R)) P = f (∑ i, c i • e i) := by
  let labels := (Fintype.equivFin ι).symm
  obtain ⟨Q, values⟩ := exists_mvPolynomial_fin d _ f hf (e ∘ labels)
  apply exists_mvPolynomial_totalDegree_le f d hf e (rename labels Q)
  intro c
  rw [eval_rename]
  exact (values (c ∘ labels)).trans (congrArg f (Equiv.sum_comp labels (fun i => c i • e i)))

end Lines

end P2mPolyLines
end AlgebraicCurves.Foundations.Polynomial.Proofs.PolynomialAdditiveInterpolation

namespace AddCommGroup

open _root_.AlgebraicCurves.Foundations.Polynomial.Proofs.PolynomialAdditiveInterpolation
open _root_.MvPolynomial _root_.Finset


theorem exists_mvPolynomial_totalDegree_le_eval_eq_of_forall_exists_polynomial_zsmul_add
    {M : Type*} [AddCommGroup M] {R : Type*} [Field R] [CharZero R] (f : M → R) (d : ℕ)
    (hf : ∀ x y : M, ∃ p : Polynomial R, p.natDegree ≤ d ∧
      ∀ n : ℤ, f (n • x + y) = p.eval (n : R))
    {ι : Type*} [Fintype ι] (e : ι → M) :
    ∃ P : MvPolynomial ι R, P.totalDegree ≤ d ∧
      ∀ c : ι → ℤ, MvPolynomial.eval (fun i => (c i : R)) P = f (∑ i, c i • e i) :=
  P2mPolyLines.exists_mvPolynomial_totalDegree_le_of_linePoly f d hf e
end AddCommGroup
end ProofImplementation
