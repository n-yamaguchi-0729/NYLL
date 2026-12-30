/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Idempotents

/-! # The coordinate idempotents of the split inertia algebra -/

public section

namespace JannsenWingberg

variable {I : Type*} [Finite I] [DecidableEq I]
variable {K : I → Type*} [∀ i, Field (K i)]

private theorem field_idempotent_zero_or_one {L : Type*} [Field L] {x : L}
    (hx : x * x = x) : x = 0 ∨ x = 1 := by
  have h : x * (x - 1) = 0 := by rw [mul_sub, hx, mul_one, sub_self]
  exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp

/-- A ring automorphism of a finite product of fields permutes its coordinate
idempotents. In particular an involution can only fix or exchange these factors. -/
theorem exists_perm_coordinateIdempotents (S : (∀ i, K i) ≃+* (∀ i, K i)) :
    ∃ σ : Equiv.Perm I, ∀ i, S (Pi.single (M := K) i 1) = Pi.single (M := K) (σ i) 1 := by
  let e (i : I) : ∀ j, K j := Pi.single (M := K) i 1
  have heNe (i : I) : e i ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp only [e, Pi.single_eq_same, Pi.zero_apply] at hh
    exact one_ne_zero hh
  have heInj : Function.Injective e := by
    intro i j h
    by_contra hij
    have he := congrFun h i
    simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne hij] at he
    exact one_ne_zero he
  have hPrim (i : I) (x : ∀ j, K j) (hx : x * x = x) (hSupp : e i * x = x) :
      x = 0 ∨ x = e i := by
    have hRest (j : I) (hji : j ≠ i) : x j = 0 := by
      have he := congrFun hSupp j
      simp only [e, Pi.mul_apply, Pi.single_eq_of_ne hji, zero_mul] at he
      exact he.symm
    rcases field_idempotent_zero_or_one (congrFun hx i) with h | h
    · left
      funext j
      by_cases hji : j = i
      · subst j; exact h
      · exact hRest j hji
    · right
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [e, Pi.single_eq_same] using h
      · rw [hRest j hji]
        exact (Pi.single_eq_of_ne hji _).symm
  have hExists (i : I) : ∃ j, S (e i) = e j := by
    let u := S (e i)
    have hu : u ≠ 0 := fun h => heNe i (S.injective (h.trans (map_zero S).symm))
    have he (a : I) : e a * e a = e a := by
      change Pi.single (M := K) a 1 * Pi.single (M := K) a 1 = Pi.single (M := K) a 1
      rw [← Pi.single_mul, one_mul]
    have huIdem : u * u = u := by
      change S (e i) * S (e i) = S (e i)
      rw [← map_mul, he i]
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    have huj : u j = 1 := (field_idempotent_zero_or_one (congrFun huIdem j)).resolve_left hj
    have hSel : u * e j = e j := by
      funext a
      by_cases ha : a = j
      · subst a
        simp only [e, Pi.mul_apply, Pi.single_eq_same, mul_one, huj]
      · simp only [e, Pi.mul_apply, Pi.single_eq_of_ne ha, mul_zero]
    let x := S.symm (e j)
    have hxIdem : x * x = x := by
      change S.symm (e j) * S.symm (e j) = S.symm (e j)
      rw [← map_mul, he j]
    have hxSupp : e i * x = x := by
      apply S.injective
      change S (e i * S.symm (e j)) = S (S.symm (e j))
      rw [map_mul, S.apply_symm_apply, hSel]
    rcases hPrim i x hxIdem hxSupp with hx | hx
    · apply False.elim (heNe j ?_)
      have h := congrArg S hx
      change S (S.symm (e j)) = S 0 at h
      rwa [S.apply_symm_apply, map_zero] at h
    · refine ⟨j, ?_⟩
      have h := congrArg S hx
      change S (S.symm (e j)) = S (e i) at h
      rw [S.apply_symm_apply] at h
      exact h.symm
  choose σ hσ using hExists
  have hinj : Function.Injective σ := by
    intro i j h
    apply heInj
    apply S.injective
    rw [hσ, hσ, h]
  let π := Equiv.ofBijective σ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  exact ⟨π, hσ⟩

omit [Finite I] in
/-- An involution of a product of fields induces an involution on a coordinate
whose idempotent it fixes, with the same action on that coordinate. -/
theorem exists_coordinateEquiv_of_fixedIdempotent (S : (∀ j, K j) ≃+* (∀ j, K j))
    (hInv : Function.Involutive S) (i : I) (hFix : S (Pi.single (M := K) i 1) = Pi.single i 1) :
    ∃ A : K i ≃+* K i, Function.Involutive A ∧ ∀ x : (∀ j, K j), A (x i) = S x i := by
  let φ : K i →+* K i :=
    { toFun := fun x => S (Pi.single (M := K) i x) i
      map_zero' := by rw [Pi.single_zero, map_zero]; rfl
      map_one' := by rw [hFix, Pi.single_eq_same]
      map_add' := fun x y => by
        rw [Pi.single_add, map_add]
        rfl
      map_mul' := fun x y => by
        rw [Pi.single_mul, map_mul]
        rfl }
  have hEval (x : ∀ j, K j) : φ (x i) = S x i := by
    have h : Pi.single (M := K) i (x i) = Pi.single (M := K) i 1 * x := by
      funext j
      by_cases hij : j = i
      · subst j
        simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne hij, zero_mul]
    change S (Pi.single (M := K) i (x i)) i = _
    rw [h, map_mul, hFix, Pi.mul_apply, Pi.single_eq_same, one_mul]
  have hInvφ : Function.Involutive φ := by
    intro x
    change φ (S (Pi.single (M := K) i x) i) = x
    rw [hEval, hInv (Pi.single (M := K) i x), Pi.single_eq_same]
  let A := RingEquiv.ofBijective φ hInvφ.bijective
  exact ⟨A, hInvφ, hEval⟩

end JannsenWingberg
