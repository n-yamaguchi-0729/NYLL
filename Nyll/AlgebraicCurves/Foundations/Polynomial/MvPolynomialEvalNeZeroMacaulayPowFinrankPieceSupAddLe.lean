/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSupSpanSingletonSuccAddFinrankPieceEq
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanHomogeneousMemSpan

/-! # The generic hyperplane bound

Induct on degree plus the Hilbert function. A general section reduces the latter,
while the colon ideal reduces the degree. The two sections commute and multiplication
by the first equation sends multiples of the second back into the second ideal.
This gives the numerical recursion entirely in the original polynomial ring.
-/

@[expose] public section

universe u

namespace MvPolynomial

open AlgebraicGeometry.HilbertFunctor
open AlgebraicCurves.Foundations.Polynomial.Proofs
open MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (W)
open MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span.GotzRegD (exists_eq_sum_X_mul)

variable {n : ℕ} {K : Type u} [Field K]

section

variable {J : Ideal (MvPolynomial (Fin (n + 1)) K)}

theorem finrank_piece_anti {I : Ideal (MvPolynomial (Fin (n + 1)) K)} (incl : I ≤ J) (d : ℕ) :
    Module.finrank K (piece J d) ≤ Module.finrank K (piece I d) := by
  have le : W n K I d ≤ W n K J d := fun x hx => incl (show (x : MvPolynomial _ K) ∈ I from hx)
  exact (Submodule.factor le).finrank_le_finrank_of_surjective (Submodule.factor_surjective le)

theorem mem_of_piece_vanishes {d : ℕ} (zero : Module.finrank K (piece J d) = 0)
    (p : MvPolynomial (Fin (n + 1)) K) (hp : p.IsHomogeneous d) : p ∈ J := by
  have : Subsingleton (piece J d) := Module.finrank_zero_iff.mp zero
  let x : ↥(homogeneousSubmodule (Fin (n + 1)) K d) := ⟨p, hp⟩
  exact (Submodule.Quotient.mk_eq_zero (W n K J d) (x := x)).mp
    (Subsingleton.elim (Submodule.Quotient.mk x : piece J d) 0)

end

namespace Hyperplane

/-- Certify the rank at a point by restricting to a split copy of the image. -/
private theorem rankWitness {E F : Type u} [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] {N : ℕ}
    (f : (Fin N → K) → E →ₗ[K] F) (g : Fin N → E →ₗ[K] F)
    (linear : ∀ a x, f a x = ∑ i, a i • g i x) (a₀ : Fin N → K) :
    ∃ G : MvPolynomial (Fin N) K, G ≠ 0 ∧ ∀ a, eval a G ≠ 0 →
      Module.finrank K ↥(LinearMap.range (f a₀)) ≤ Module.finrank K ↥(LinearMap.range (f a)) := by
  classical
  let R := LinearMap.range (f a₀)
  let B := Module.finBasis K ↥R
  obtain ⟨π, proj⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  choose v hv using fun i =>
    (show ∃ x, f a₀ x = (B i).val from LinearMap.mem_range.mp (B i).property)
  let lift := B.constr K v
  let T := fun a => π ∘ₗ (f a ∘ₗ lift)
  have base : T a₀ = LinearMap.id := by
    apply B.ext
    intro i
    change π (f a₀ (B.constr K v (B i))) = B i
    rw [B.constr_basis, hv]
    exact LinearMap.congr_fun proj (B i)
  let M : Matrix (Fin (Module.finrank K ↥R)) (Fin (Module.finrank K ↥R))
      (MvPolynomial (Fin N) K) := Matrix.of fun i j =>
    ∑ k, X k * C (B.repr (π (g k (lift (B j)))) i)
  have determinant (a : Fin N → K) : eval a M.det = LinearMap.det (T a) := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix B]
    apply congrArg Matrix.det
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (eval a) (M i j) = B.repr (π (f a (lift (B j)))) i
    rw [linear]
    simp only [M, Matrix.of_apply, map_sum, map_mul, eval_X, eval_C, map_smul,
      sum_apply, smul_apply, smul_eq_mul]
  refine ⟨M.det, ?_, fun a ha => ?_⟩
  · intro zero
    have h := determinant a₀
    rw [zero, map_zero, base, LinearMap.det_id] at h
    exact zero_ne_one h
  rw [determinant] at ha
  have inj : Function.Injective (T a) := LinearMap.ker_eq_bot.mp
    (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ha))
  exact ((f a).rangeRestrict ∘ₗ lift).finrank_le_finrank_of_injective fun _ _ eq =>
    inj (congrArg (fun y : ↥(LinearMap.range (f a)) => π y.val) eq)

local notation "P" => MvPolynomial (Fin (n + 1)) K
local notation "A" => Fin (n + 1) → K

private noncomputable def form (a : A) : P := ∑ i, C (a i) * X i

private theorem degree (a : A) : (form a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i

private abbrev Graded (J : Ideal P) := ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J

private noncomputable def cut (J : Ideal P) (a : A) := J ⊔ Ideal.span {form a}

private theorem gradedCut {J : Ideal P} (h : Graded J) (a : A) : Graded (cut J a) := by
  intro p hp i
  change p ∈ J ⊔ Ideal.span {form a} at hp
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  exact Submodule.add_mem_sup (h x hx i) (homogeneousComponent_mem_span {form a}
    (fun z hz => ⟨1, (Set.mem_singleton_iff.mp hz).symm ▸ degree a⟩) y hy i)

private theorem gradedColon {J : Ideal P} (h : Graded J) (a : A) :
    Graded (Submodule.colon J {form a}) := by
  intro p hp i
  apply Submodule.mem_colon_singleton.mpr
  change homogeneousComponent i p * form a ∈ J
  rw [← homogeneousComponent_mul_of_isHomogeneous_right (degree a)]
  exact h _ (Submodule.mem_colon_singleton.mp hp) _

private noncomputable def dim (J : Ideal P) (d : ℕ) := Module.finrank K (piece J d)

private theorem splitDim {J : Ideal P} (h : Graded J) (d : ℕ) (a : A) :
    dim J (d + 1) = dim (Submodule.colon J {form a}) d + dim (cut J a) (d + 1) :=
  finrank_piece_colon J h _ (degree a) d

private theorem minimal {J : Ideal P} (h : Graded J) (d : ℕ) :
    ∃ G : P, G ≠ 0 ∧ ∀ a, eval a G ≠ 0 →
      ∀ b, dim (cut J a) (d + 1) ≤ dim (cut J b) (d + 1) := by
  classical
  let f := fun a => timesLinear J _ (degree a) d
  let g := fun i => timesLinear J (X i) (isHomogeneous_X K i) d
  have linear : ∀ a x, f a x = ∑ i, a i • g i x := by
    intro a x
    unfold f g timesLinear
    simp only [LinearMap.comp_apply, ← map_smul, ← map_sum]
    apply congrArg (W n K J (d + 1)).mkQ
    apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      Submodule.subtype_apply, map_smul,
      Submodule.coe_sum, SetLike.val_smul, form, Finset.mul_sum, smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  have ex : ∃ k : ℕ, ∃ a, dim (cut J a) (d + 1) = k := ⟨_, 0, rfl⟩
  obtain ⟨a₀, eq⟩ := Nat.find_spec ex
  obtain ⟨G, ne, witness⟩ := rankWitness f g linear a₀
  refine ⟨G, ne, fun a ha b => ?_⟩
  have small : Nat.find ex ≤ dim (cut J b) (d + 1) := Nat.find_min' ex ⟨b, rfl⟩
  have add (u : A) : dim (cut J u) (d + 1) + Module.finrank K ↥(LinearMap.range (f u)) =
      dim J (d + 1) := finrank_section_range J h _ (degree u) d
  have := witness a ha
  have first := add a₀
  have second := add a
  omega

private theorem drop {J : Ideal P} (h : Graded J) (d : ℕ) (a : A)
    (small : ∀ b, dim (cut J a) (d + 1) ≤ dim (cut J b) (d + 1))
    (positive : 0 < dim J (d + 1)) : dim (cut J a) (d + 1) < dim J (d + 1) := by
  by_contra hfail
  have bad := le_of_not_gt hfail
  have zero : Module.finrank K (piece J (d + 1)) = 0 := by
    apply Module.finrank_zero_iff.mpr
    apply (subsingleton_iff_forall_eq 0).mpr
    intro q
    obtain ⟨x, rfl⟩ := (W n K J (d + 1)).mkQ_surjective q
    erw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x.val ∈ J
    obtain ⟨u, hu, eq⟩ := exists_eq_sum_X_mul d x.val x.property
    rw [eq]
    apply J.sum_mem
    intro i _
    let b : A := Pi.single i 1
    have formX : form b = X i := by
      rw [form, Finset.sum_eq_single i]
      · rw [show b i = 1 from Pi.single_eq_same i 1, C_1, one_mul]
      · intro j _ ne
        rw [show b j = 0 by simp only [ne_eq, ne, not_false_eq_true, Pi.single_eq_of_ne,
                              b], C_0, zero_mul]
      exact fun h => (h (Finset.mem_univ _)).elim
    have z : dim (Submodule.colon J {form b}) d = 0 := by
      have := splitDim h d b
      have le := small b
      omega
    have inc := Submodule.mem_colon_singleton.mp (mem_of_piece_vanishes
      (J := Submodule.colon J {form b}) z _ (hu i))
    rw [smul_eq_mul, formX, mul_comm] at inc
    exact inc
  exact positive.ne' zero


private theorem crossed {J : Ideal P} (h : Graded J) (d : ℕ) (a b : A) :
    dim (cut J b) (d + 1) ≤ dim (cut (Submodule.colon J {form a}) b) d +
      dim (cut (cut J a) b) (d + 1) := by
  have inc : cut (Submodule.colon J {form a}) b ≤ Submodule.colon (cut J b) {form a} := by
    refine sup_le ?_ ?_
    · intro x hx
      exact Submodule.mem_colon_singleton.mpr
        (Ideal.mem_sup_left (Submodule.mem_colon_singleton.mp hx))
    intro x hx
    apply Submodule.mem_colon_singleton.mpr
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hx)
  rw [splitDim (gradedCut h b) d a]
  have commute : cut (cut J b) a = cut (cut J a) b := by
    unfold cut
    rw [sup_right_comm]
  rw [commute]
  exact Nat.add_le_add_right (finrank_piece_anti inc d) _

variable [Infinite K]

private theorem bound (k : ℕ) :
    ∀ (d : ℕ) (J : Ideal P), Graded J → d + dim J (d + 1) = k →
      ∃ G : P, G ≠ 0 ∧ ∀ a, eval a G ≠ 0 →
        Nat.macaulayPow (d + 1) (dim (cut J a) (d + 1)) + dim J (d + 1) ≤
          Nat.macaulayPow (d + 1) (dim J (d + 1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro d J h size
    obtain ⟨G, ne, minG⟩ := minimal h d
    refine ⟨G, ne, fun a ha => ?_⟩
    have m := minG a ha
    rcases Nat.eq_zero_or_pos (dim J (d + 1)) with zero | pos
    · have le : dim (cut J a) (d + 1) ≤ dim J (d + 1) :=
        finrank_piece_anti (show J ≤ cut J a from le_sup_left) _
      rw [Nat.eq_zero_of_le_zero (le.trans_eq zero), zero, add_zero]
    have less := drop h d a m pos
    cases d with
    | zero =>
      rw [Nat.Macaulay.macaulayPow_one, Nat.Macaulay.macaulayPow_one,
        Nat.choose_succ_succ' (dim J 1) 1, Nat.choose_one_right, add_comm]
      exact Nat.add_le_add_left (Nat.choose_le_choose _ less) _
    | succ d =>
      let I := Submodule.colon J {form a}
      have sum : dim J (d + 1 + 1) = dim I (d + 1) + dim (cut J a) (d + 1 + 1) :=
        splitDim h (d + 1) a
      obtain ⟨U, u, first⟩ := ih (d + dim I (d + 1)) (by omega) d I (gradedColon h a) rfl
      obtain ⟨V, v, second⟩ := ih (d + 1 + dim (cut J a) (d + 1 + 1)) (by omega)
        (d + 1) (cut J a) (gradedCut h a) rfl
      obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero ne (mul_ne_zero u v))
      simp only [map_mul, mul_ne_zero_iff] at hb
      have same := le_antisymm (m b) (minG b hb.1 a)
      have chain := same.le.trans (crossed h (d + 1) a b)
      have key := Nat.macaulayPow_add_add_le_macaulayPow_add_of_le_add (d + 1) _ _ _ _
        (Nat.succ_pos d) chain (first b hb.2.1) (second b hb.2.2)
      rw [sum, add_comm (dim I _)]
      exact key

theorem _root_.MvPolynomial.exists_forall_eval_ne_zero_macaulayPow_finrank_piece_sup_add_le
    (n d : ℕ) (hd : 1 ≤ d) (K : Type u) [Field K] [Infinite K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, eval a G ≠ 0 →
      Nat.macaulayPow d (Module.finrank K (piece (J ⊔ Ideal.span {∑ i, C (a i) * X i}) d)) +
          Module.finrank K (piece J d) ≤
        Nat.macaulayPow d (Module.finrank K (piece J d)) := by
  cases d with
  | zero => exact (Nat.not_succ_le_zero _ hd).elim
  | succ d => exact bound _ d J hJ rfl

end Hyperplane
end MvPolynomial
