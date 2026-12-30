/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# The model character operator and weighted trace

For a finite group with normal inertia subgroup and a generator modulo inertia,
the operator `χ(σ) Eχ - Rσ` has kernel the cyclotomic line. Over a finite
coefficient ring its range is the kernel of the weighted trace. This is the
finite linear calculation in §6 of the manuscript.
-/

@[expose] public section

open scoped BigOperators

namespace JannsenWingberg

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- Right translation on coefficient functions. -/
def characterRightTranslation (σ : Δ) : (Δ → R) →ₗ[R] (Δ → R) where
  toFun a t := a (t * σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The right-translation action on functions, with inverse given by translation by `t⁻¹`. -/
def characterRightTranslationAction : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) where
  toFun t :=
    { toLinearMap := characterRightTranslation t
      invFun := characterRightTranslation t⁻¹
      left_inv := fun a => funext fun z => by
        change a ((z * t⁻¹) * t) = a z
        rw [mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun a => funext fun z => by
        change a ((z * t) * t⁻¹) = a z
        rw [mul_assoc, mul_inv_cancel, mul_one] }
  map_one' := by
    ext a z
    change a (z * 1) = a z
    rw [mul_one]
  map_mul' s t := by
    ext a z
    change a (z * (s * t)) = a ((z * s) * t)
    rw [mul_assoc]

/-- Divide a coefficient function pointwise by the character. -/
def divideByCharacter (χ : Δ →* Rˣ) : (Δ → R) ≃ₗ[R] (Δ → R) where
  toFun a t := (↑(χ t)⁻¹ : R) * a t
  invFun a t := (χ t : R) * a t
  left_inv a := by
    funext t
    change (χ t : R) * ((↑(χ t)⁻¹ : R) * a t) = a t
    rw [← mul_assoc, Units.mul_inv, one_mul]
  right_inv a := by
    funext t
    change (↑(χ t)⁻¹ : R) * ((χ t : R) * a t) = a t
    rw [← mul_assoc, Units.inv_mul, one_mul]
  map_add' a b := funext fun t => mul_add _ (a t) (b t)
  map_smul' r a := by
    funext t
    change (↑(χ t)⁻¹ : R) * (r * a t) = r * ((↑(χ t)⁻¹ : R) * a t)
    rw [mul_left_comm]

variable (N : Subgroup Δ) [Fintype N]

/-- The ordinary average of a coefficient function over right inertia cosets. -/
def inertiaCharacterAverage (invOrder : R) : (Δ → R) →ₗ[R] (Δ → R) where
  toFun a t := invOrder * ∑ n : N, a (t * n)
  map_add' a b := funext fun t => by
    change invOrder * (∑ n : N, (a (t * n) + b (t * n))) =
      invOrder * (∑ n : N, a (t * n)) + invOrder * ∑ n : N, b (t * n)
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' r a := funext fun t => by
    change invOrder * (∑ n : N, r * a (t * n)) = r * (invOrder * ∑ n : N, a (t * n))
    rw [← Finset.mul_sum, mul_left_comm]

/-- The character-weighted inertia average. -/
def weightedCharacterAverage (invOrder : R) (χ : Δ →* Rˣ) : (Δ → R) →ₗ[R] (Δ → R) :=
  (divideByCharacter χ).symm.toLinearMap.comp
    ((inertiaCharacterAverage N invOrder).comp (divideByCharacter χ).toLinearMap)

/-- The weighted average has coefficient `χ(n)⁻¹ / |N|` at the point `t * n`. -/
theorem weightedCharacterAverage_apply (invOrder : R) (χ : Δ →* Rˣ) (a : Δ → R) (t : Δ) :
    weightedCharacterAverage N invOrder χ a t =
      invOrder * ∑ n : N, (↑(χ n)⁻¹ : R) * a (t * n) := by
  change (χ t : R) * (invOrder * ∑ n : N, (↑(χ (t * n))⁻¹ : R) * a (t * n)) = _
  rw [mul_left_comm (χ t : R), Finset.mul_sum]
  apply congrArg (invOrder * ·)
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, mul_inv_rev, Units.val_mul]
  calc
    _ = (↑(χ n)⁻¹ : R) * ((χ t : R) * ↑(χ t)⁻¹) * a (t * n) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

/-- The finite model character operator `χ(σ) Eχ − Rσ`. -/
def modelCharacterOperator (invOrder : R) (χ : Δ →* Rˣ) (σ : Δ) :
    (Δ → R) →ₗ[R] (Δ → R) :=
  (χ σ : R) • weightedCharacterAverage N invOrder χ - characterRightTranslation σ

private theorem avg_invariant (invOrder : R) (a : Δ → R) (t : Δ) (n : N) :
    inertiaCharacterAverage N invOrder a (t * n) = inertiaCharacterAverage N invOrder a t := by
  apply congrArg (invOrder * ·)
  apply Fintype.sum_equiv (Equiv.mulLeft n)
  intro z
  change a ((t * n.val) * z.val) = a (t * (n.val * z.val))
  rw [mul_assoc]

private theorem avg_eq_self (invOrder : R) (hOrder : invOrder * (Fintype.card N : R) = 1)
    {a : Δ → R} (ha : ∀ t (n : N), a (t * n) = a t) :
    inertiaCharacterAverage N invOrder a = a := by
  funext t
  change invOrder * (∑ n : N, a (t * n)) = a t
  simp only [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hOrder, one_mul]

variable [N.Normal]

private theorem avg_rightTranslation (invOrder : R) (σ : Δ) (a : Δ → R) :
    inertiaCharacterAverage N invOrder (characterRightTranslation σ a) =
      characterRightTranslation σ (inertiaCharacterAverage N invOrder a : Δ → R) := by
  funext t
  apply congrArg (invOrder * ·)
  apply Fintype.sum_equiv (MulAut.conjNormal σ : MulAut N).symm.toEquiv
  intro n
  change a ((t * n.val) * σ) = a ((t * σ) * ↑((MulAut.conjNormal σ).symm n))
  rw [MulAut.conjNormal_symm_apply]
  congr 1
  group

omit [N.Normal] in
private theorem erase_character (invOrder : R) (χ : Δ →* Rˣ) (σ : Δ) (a : Δ → R) :
    divideByCharacter χ (modelCharacterOperator N invOrder χ σ a) =
      (χ σ : R) • (inertiaCharacterAverage N invOrder (divideByCharacter χ a) -
        characterRightTranslation σ (divideByCharacter χ a)) := by
  funext t
  change (↑(χ t)⁻¹ : R) * ((χ σ : R) *
      ((χ t : R) * inertiaCharacterAverage N invOrder (divideByCharacter χ a) t) -
      a (t * σ)) =
    (χ σ : R) * (inertiaCharacterAverage N invOrder (divideByCharacter χ a) t -
      (↑(χ (t * σ))⁻¹ : R) * a (t * σ))
  rw [map_mul, mul_inv_rev, Units.val_mul, mul_sub, mul_sub]
  congr 1
  · rw [mul_left_comm (↑(χ t)⁻¹ : R), ← mul_assoc (↑(χ t)⁻¹ : R), Units.inv_mul, one_mul]
  · rw [mul_assoc (↑(χ σ)⁻¹ : R), ← mul_assoc (χ σ : R), Units.mul_inv, one_mul]

private theorem eq_const_of_avg_eq_shift (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (σ : Δ)
    (hGen : Subgroup.closure ((N : Set Δ) ∪ {σ}) = ⊤)
    {a : Δ → R} (ha : inertiaCharacterAverage N invOrder a = characterRightTranslation σ a) :
    ∀ t, a t = a 1 := by
  let E := inertiaCharacterAverage N invOrder
  let S := characterRightTranslation (R := R) σ
  have hShiftInj : Function.Injective S := by
    intro f g h
    funext t
    have ht := congrFun h (t * σ⁻¹)
    change f ((t * σ⁻¹) * σ) = g ((t * σ⁻¹) * σ) at ht
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using ht
  have hFixed : E a = a := hShiftInj (calc
    S (E a) = E (S a) := (avg_rightTranslation N invOrder σ a).symm
    _ = E (E a) := congrArg E ha.symm
    _ = E a := avg_eq_self N invOrder hOrder (avg_invariant N invOrder a)
    _ = S a := ha)
  have hStableN (n : N) (t : Δ) : a (t * n) = a t := by
    rw [← hFixed]
    exact avg_invariant N invOrder a t n
  have hStableS (t : Δ) : a (t * σ) = a t :=
    congrFun (ha.symm.trans hFixed) t
  have hStable (x : Δ) : ∀ t, a (t * x) = a t := by
    have hx : x ∈ Subgroup.closure ((N : Set Δ) ∪ {σ}) := by
      rw [hGen]
      exact Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
        rcases hy with hy | hy
        · exact hStableN ⟨y, hy⟩
        · rw [Set.mem_singleton_iff] at hy
          exact hy ▸ hStableS
    | one => intro t; rw [mul_one]
    | mul y z _ _ hy hz => intro t; rw [← mul_assoc, hz, hy]
    | inv y _ hy =>
        intro t
        have hty := hy (t * y⁻¹)
        rw [mul_assoc, inv_mul_cancel, mul_one] at hty
        exact hty.symm
  intro t
  simpa only [one_mul] using hStable t 1

/-- The kernel of the model character operator is the single cyclotomic line. -/
theorem modelCharacterOperator_eq_zero_iff (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (χ : Δ →* Rˣ) (σ : Δ)
    (hGen : Subgroup.closure ((N : Set Δ) ∪ {σ}) = ⊤) (a : Δ → R) :
    modelCharacterOperator N invOrder χ σ a = 0 ↔ ∀ t, a t = (χ t : R) * a 1 := by
  constructor
  · intro ha
    have hh := erase_character N invOrder χ σ a
    rw [ha, map_zero] at hh
    have hzero : inertiaCharacterAverage N invOrder (divideByCharacter χ a) -
        characterRightTranslation σ (divideByCharacter χ a) = 0 := by
      have hz := congrArg ((↑(χ σ)⁻¹ : R) • ·) hh.symm
      simpa only [smul_smul, Units.inv_mul, one_smul, smul_zero] using hz
    have hc := eq_const_of_avg_eq_shift N invOrder hOrder σ hGen (sub_eq_zero.mp hzero)
    intro t
    change ∀ t, (↑(χ t)⁻¹ : R) * a t = (↑(χ 1)⁻¹ : R) * a 1 at hc
    have hh' := congrArg ((χ t : R) * ·) (hc t)
    simpa only [map_one, inv_one, Units.val_one, one_mul, ← mul_assoc, Units.mul_inv] using hh'
  · intro ha
    apply (divideByCharacter χ).injective
    rw [erase_character, map_zero]
    have hconst : divideByCharacter χ a = fun _ => a 1 := by
      funext t
      change (↑(χ t)⁻¹ : R) * a t = a 1
      rw [ha t, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hconst, avg_eq_self N invOrder hOrder (fun _ _ => rfl)]
    change (χ σ : R) • ((fun _ : Δ => a 1) - fun _ : Δ => a 1) = 0
    rw [sub_self, smul_zero]

variable [Fintype Δ]

/-- The weighted trace on the actual function module. -/
def modelCharacterTrace (χ : Δ →* Rˣ) : (Δ → R) →ₗ[R] R where
  toFun a := ∑ t : Δ, divideByCharacter χ a t
  map_add' a b := by
    rw [map_add]
    exact Finset.sum_add_distrib
  map_smul' r a := by
    rw [map_smul]
    exact (Finset.mul_sum Finset.univ (fun t => divideByCharacter χ a t) r).symm

omit [N.Normal] in
private theorem sum_avg_eq_sum (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (a : Δ → R) :
    ∑ t : Δ, inertiaCharacterAverage N invOrder a t = ∑ t : Δ, a t := by
  change (∑ t : Δ, invOrder * ∑ n : N, a (t * n)) = _
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h (n : N) : (∑ t : Δ, a (t * n)) = ∑ t : Δ, a t :=
    Equiv.sum_comp (Equiv.mulRight (n : Δ)) a
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hOrder, one_mul]

omit [N.Normal] in
private theorem trace_operator_zero (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (χ : Δ →* Rˣ) (σ : Δ) (a : Δ → R) :
    modelCharacterTrace χ (modelCharacterOperator N invOrder χ σ a) = 0 := by
  change ∑ t : Δ, divideByCharacter χ (modelCharacterOperator N invOrder χ σ a) t = 0
  rw [erase_character]
  change ∑ t : Δ, (χ σ : R) *
      (inertiaCharacterAverage N invOrder (divideByCharacter χ a) t -
        divideByCharacter χ a (t * σ)) = 0
  have hs : (∑ t : Δ, divideByCharacter χ a (t * σ)) =
      ∑ t : Δ, divideByCharacter χ a t :=
    Equiv.sum_comp (Equiv.mulRight σ) (divideByCharacter χ a)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_avg_eq_sum N invOrder hOrder,
    hs, sub_self, mul_zero]

/-- The trace is onto, witnessed by a function supported at the identity. -/
theorem modelCharacterTrace_surj (χ : Δ →* Rˣ) :
    Function.Surjective (modelCharacterTrace χ) := by
  classical
  intro r
  let a : Δ → R := fun t => if t = 1 then r else 0
  refine ⟨(divideByCharacter χ).symm a, ?_⟩
  change ∑ t : Δ, divideByCharacter χ ((divideByCharacter χ).symm a) t = r
  rw [LinearEquiv.apply_symm_apply]
  exact Fintype.sum_ite_eq' 1 (fun _ => r)

/-- The trace transforms by the inverse character under left translation. -/
theorem modelCharacterTrace_leftTranslation (χ : Δ →* Rˣ) (g : Δ) (a : Δ → R) :
    modelCharacterTrace χ (fun t => a (g⁻¹ * t)) =
      (↑(χ g)⁻¹ : R) * modelCharacterTrace χ a := by
  change (∑ t : Δ, (↑(χ t)⁻¹ : R) * a (g⁻¹ * t)) =
    (↑(χ g)⁻¹ : R) * ∑ t : Δ, (↑(χ t)⁻¹ : R) * a t
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
  intro t
  change (↑(χ t)⁻¹ : R) * a (g⁻¹ * t) =
    (↑(χ g)⁻¹ : R) * ((↑(χ (g⁻¹ * t))⁻¹ : R) * a (g⁻¹ * t))
  rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul,
    mul_comm (↑(χ t)⁻¹ : R) (χ g : R), mul_assoc (χ g : R),
    ← mul_assoc (↑(χ g)⁻¹ : R), Units.inv_mul, one_mul]

variable [Finite R]

/-- The image of the finite model character operator is exactly the kernel of
the weighted trace, even when `|Δ|` is not invertible. -/
theorem range_modelCharacterOperator_eq_ker_trace (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (χ : Δ →* Rˣ) (σ : Δ)
    (hGen : Subgroup.closure ((N : Set Δ) ∪ {σ}) = ⊤) :
    LinearMap.range (modelCharacterOperator N invOrder χ σ) =
      LinearMap.ker (modelCharacterTrace χ) := by
  let D := (modelCharacterOperator N invOrder χ σ).toAddMonoidHom
  let W := (modelCharacterTrace χ).toAddMonoidHom
  have hLe : D.range ≤ W.ker := by
    rintro _ ⟨a, rfl⟩
    exact AddMonoidHom.mem_ker.mpr (trace_operator_zero N invOrder hOrder χ σ a)
  have hEquiv : D.ker ≃ R :=
    { toFun := fun a => a.val 1
      invFun := fun r => ⟨fun t => (χ t : R) * r, AddMonoidHom.mem_ker.mpr
        ((modelCharacterOperator_eq_zero_iff N invOrder hOrder χ σ hGen _).mpr
          (fun t => by rw [map_one, Units.val_one, one_mul]))⟩
      left_inv := fun a => Subtype.ext (funext fun t =>
        ((modelCharacterOperator_eq_zero_iff N invOrder hOrder χ σ hGen _).mp
          (AddMonoidHom.mem_ker.mp a.property) t).symm)
      right_inv := fun r => by
        change (χ 1 : R) * r = r
        rw [map_one, Units.val_one, one_mul] }
  have hD := AddSubgroup.card_ker_mul_card_range D
  have hW := AddSubgroup.card_ker_mul_card_of_surjective
    (f := W) (modelCharacterTrace_surj χ)
  rw [Nat.card_congr hEquiv, Nat.mul_comm] at hD
  have hCard : Nat.card D.range = Nat.card W.ker :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (hD.trans hW.symm)
  apply Submodule.toAddSubgroup_injective
  rw [LinearMap.range_toAddSubgroup, LinearMap.ker_toAddSubgroup]
  exact AddSubgroup.eq_of_le_of_card_ge hLe hCard.ge

/-- The trace identifies the cokernel of the model character operator with the scalar ring. -/
noncomputable def modelCharacterTraceQuotientEquiv (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (χ : Δ →* Rˣ) (σ : Δ)
    (hGen : Subgroup.closure ((N : Set Δ) ∪ {σ}) = ⊤) :
    ((Δ → R) ⧸ LinearMap.range (modelCharacterOperator N invOrder χ σ)) ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _
      (range_modelCharacterOperator_eq_ker_trace N invOrder hOrder χ σ hGen)).trans
    ((modelCharacterTrace χ).quotKerEquivOfSurjective (modelCharacterTrace_surj χ))

/-- The induced map sends a class to the weighted trace of its representative. -/
theorem modelCharacterTraceQuotientEquiv_mk (invOrder : R)
    (hOrder : invOrder * (Fintype.card N : R) = 1) (χ : Δ →* Rˣ) (σ : Δ)
    (hGen : Subgroup.closure ((N : Set Δ) ∪ {σ}) = ⊤) (a : Δ → R) :
    modelCharacterTraceQuotientEquiv N invOrder hOrder χ σ hGen (Submodule.Quotient.mk a) =
      modelCharacterTrace χ a := by
  simp only [modelCharacterTraceQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]


end JannsenWingberg
