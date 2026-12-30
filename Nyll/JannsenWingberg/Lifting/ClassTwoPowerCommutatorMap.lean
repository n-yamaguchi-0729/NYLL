/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Nyll.JannsenWingberg.Lifting.TwoLayerPower

/-! # The canonical power and exterior-square map of a central extension -/

public section

namespace JannsenWingberg

open scoped commutatorElement

variable {p : ℕ} {C V B : Type*} [Group C] [CommGroup V] [CommGroup B]
  [Module (ZMod p) (Additive V)] [Module (ZMod p) (Additive B)]

local notation "R" => ZMod p
local notation "D" => Additive V
local notation "A" => Additive B

private def alternatingPair (f : D →ₗ[R] D →ₗ[R] A) (h : ∀ x, f x x = 0) :
    D [⋀^Fin 2]→ₗ[R] A where
  toFun v := f (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        map_add, LinearMap.add_apply]
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1), map_add]
  map_update_smul' v i a x := by
    fin_cases i
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        RingHom.id_apply, map_smul, LinearMap.smul_apply]
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1), RingHom.id_apply, map_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      change f (v 0) (v 1) = 0
      rw [hv, h]
    · change v 1 = v 0 at hv
      change f (v 0) (v 1) = 0
      rw [hv, h]
    · exact False.elim (hij rfl)

private theorem commutator_mul_left_of_central (x y z : C)
    (h : ⁅y, z⁆ ∈ Subgroup.center C) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  have hx := Subgroup.mem_center_iff.mp h x
  rw [hx, mul_inv_cancel_right]
  exact (Subgroup.mem_center_iff.mp h ⁅x, z⁆).symm

private theorem commutator_mul_right_of_central (x y z : C)
    (h : ⁅x, z⁆ ∈ Subgroup.center C) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have hy := Subgroup.mem_center_iff.mp h y
  rw [mul_assoc ⁅x, y⁆ y, hy, ← mul_assoc ⁅x, y⁆, mul_inv_cancel_right]

/-- Powers and commutators of arbitrary lifts determine a linear map from the first
layer and its exterior square into the central kernel. -/
theorem exists_classTwoPowerCommutatorLinearMap (hp : Odd p)
    (q : C →* V) (hq : Function.Surjective q) (ι : B →* C) (hι : Function.Injective ι)
    (hRange : ι.range = q.ker) (hCentral : ι.range ≤ Subgroup.center C) :
    ∃ θ : (D × ⋀[R]^2 D) →ₗ[R] A,
      (∀ x : C, ι (θ (Additive.ofMul (q x), 0)).toMul = x ^ p) ∧
      ∀ x y : C, ι (θ (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q x),
        Additive.ofMul (q y)])).toMul = ⁅x, y⁆ := by
  classical
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let l (v : D) : C := s v.toMul
  have hl (v : D) : q (l v) = v.toMul := hs v.toMul
  have hKCenter : q.ker ≤ Subgroup.center C := hRange.ge.trans hCentral
  have hPowKer (x : C) : x ^ p ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_pow]
    exact congrArg Additive.toMul (ZModModule.char_nsmul_eq_zero (n := p) (Additive.ofMul (q x)))
  have hCommKer (x y : C) : ⁅x, y⁆ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hKExp (x : C) (hx : x ∈ q.ker) : x ^ p = 1 := by
    obtain ⟨a, rfl⟩ := show x ∈ ι.range from hRange.symm ▸ hx
    rw [← map_pow, ← map_one ι]
    exact congrArg ι
      (congrArg Additive.toMul (ZModModule.char_nsmul_eq_zero (n := p) (Additive.ofMul a)))
  let mk (x : C) (hx : x ∈ q.ker) : A :=
    Additive.ofMul (show x ∈ ι.range from hRange.symm ▸ hx).choose
  have hmk (x : C) (hx : x ∈ q.ker) : ι (mk x hx).toMul = x :=
    (show x ∈ ι.range from hRange.symm ▸ hx).choose_spec
  have hRatio {x y : C} (h : q x = q y) : x * y⁻¹ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hPowEq {x y : C} (h : q x = q y) : x ^ p = y ^ p := by
    have hz := hRatio h
    have hc : Commute (x * y⁻¹) y := (Subgroup.mem_center_iff.mp (hKCenter hz) y).symm
    calc
      x ^ p = (x * y⁻¹ * y) ^ p := by rw [inv_mul_cancel_right]
      _ = y ^ p := by rw [hc.mul_pow, hKExp _ hz, one_mul]
  have hCommMulLeft (x y z : C) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ :=
    commutator_mul_left_of_central x y z (hKCenter (hCommKer y z))
  have hCommMulRight (x y z : C) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ :=
    commutator_mul_right_of_central x y z (hKCenter (hCommKer x z))
  have hCommEqLeft {x y : C} (h : q x = q y) (z : C) : ⁅x, z⁆ = ⁅y, z⁆ := by
    have hc := Subgroup.mem_center_iff.mp (hKCenter (hRatio h)) z
    calc
      ⁅x, z⁆ = ⁅x * y⁻¹ * y, z⁆ := by rw [inv_mul_cancel_right]
      _ = ⁅y, z⁆ := by
        rw [hCommMulLeft, commutatorElement_eq_one_iff_mul_comm.mpr hc.symm, one_mul]
  have hCommEqRight {x y : C} (h : q x = q y) (z : C) : ⁅z, x⁆ = ⁅z, y⁆ := by
    have hc := Subgroup.mem_center_iff.mp (hKCenter (hRatio h)) z
    calc
      ⁅z, x⁆ = ⁅z, x * y⁻¹ * y⁆ := by rw [inv_mul_cancel_right]
      _ = ⁅z, y⁆ := by
        rw [hCommMulRight, commutatorElement_eq_one_iff_mul_comm.mpr hc, one_mul]
  let power (v : D) := mk (l v ^ p) (hPowKer (l v))
  let bracket (v w : D) := mk ⁅l v, l w⁆ (hCommKer (l v) (l w))
  have hPower (v : D) (x : C) (hx : q x = v.toMul) : ι (power v).toMul = x ^ p :=
    (hmk (l v ^ p) (hPowKer (l v))).trans (hPowEq ((hl v).trans hx.symm))
  have hBracket (v w : D) (x y : C) (hx : q x = v.toMul) (hy : q y = w.toMul) :
      ι (bracket v w).toMul = ⁅x, y⁆ :=
    (hmk ⁅l v, l w⁆ (hCommKer (l v) (l w))).trans <|
      (hCommEqLeft ((hl v).trans hx.symm) (l w)).trans
      (hCommEqRight ((hl w).trans hy.symm) x)
  have hAddLift (v w : D) : q (l v * l w) = (v + w).toMul := by
    rw [map_mul, hl, hl, toMul_add]
  have hPOne : power 0 = 0 := by
    apply Additive.toMul.injective
    apply hι
    rw [hPower 0 1 (map_one q), one_pow, toMul_zero, map_one]
  have hPAdd (v w : D) : power (v + w) = power v + power w := by
    apply Additive.toMul.injective
    apply hι
    rw [toMul_add, map_mul, hPower _ _ (hAddLift v w), hPower _ _ (hl v),
      hPower _ _ (hl w)]
    let z := ⁅l w, l v⁆
    have hk : z ∈ q.ker := hCommKer (l w) (l v)
    have hc (x : C) : Commute z x := (Subgroup.mem_center_iff.mp (hKCenter hk) x).symm
    exact LowerQCentral.odd_mul_pow_of_commuting_commutator hp (hc (l v)) (hc (l w)) (hKExp z hk)
  have hBZeroL (w : D) : bracket 0 w = 0 := by
    apply Additive.toMul.injective
    apply hι
    rw [hBracket 0 w 1 (l w) (map_one q) (hl w), commutatorElement_one_left,
      toMul_zero, map_one]
  have hBZeroR (v : D) : bracket v 0 = 0 := by
    apply Additive.toMul.injective
    apply hι
    rw [hBracket v 0 (l v) 1 (hl v) (map_one q), commutatorElement_one_right,
      toMul_zero, map_one]
  have hBAddL (v w z : D) : bracket (v + w) z = bracket v z + bracket w z := by
    apply Additive.toMul.injective
    apply hι
    rw [toMul_add, map_mul, hBracket _ _ _ _ (hAddLift v w) (hl z),
      hBracket _ _ _ _ (hl v) (hl z), hBracket _ _ _ _ (hl w) (hl z), hCommMulLeft]
  have hBAddR (v w z : D) : bracket v (w + z) = bracket v w + bracket v z := by
    apply Additive.toMul.injective
    apply hι
    rw [toMul_add, map_mul, hBracket _ _ _ _ (hl v) (hAddLift w z),
      hBracket _ _ _ _ (hl v) (hl w), hBracket _ _ _ _ (hl v) (hl z), hCommMulRight]
  let P : D →ₗ[R] A :=
    ({ toFun := power, map_zero' := hPOne, map_add' := hPAdd } : D →+ A).toZModLinearMap p
  let F (v : D) : D →ₗ[R] A :=
    ({ toFun := bracket v, map_zero' := hBZeroR v, map_add' := hBAddR v } :
      D →+ A).toZModLinearMap p
  let L : D →ₗ[R] D →ₗ[R] A :=
    ({ toFun := F
       map_zero' := LinearMap.ext fun w => hBZeroL w
       map_add' := fun v w => LinearMap.ext fun z => hBAddL v w z } :
      D →+ (D →ₗ[R] A)).toZModLinearMap p
  have hAlt (v : D) : L v v = 0 := by
    apply Additive.toMul.injective
    apply hι
    change ι (bracket v v).toMul = ι (0 : A).toMul
    rw [hBracket v v (l v) (l v) (hl v) (hl v), commutatorElement_self, toMul_zero, map_one]
  let J := exteriorPower.alternatingMapLinearEquiv (alternatingPair L hAlt)
  refine ⟨P.coprod J, ?_, ?_⟩
  · intro x
    rw [LinearMap.coprod_apply, map_zero, add_zero]
    exact hPower (Additive.ofMul (q x)) x rfl
  · intro x y
    rw [LinearMap.coprod_apply, map_zero, zero_add,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact hBracket (Additive.ofMul (q x)) (Additive.ofMul (q y)) x y rfl rfl

/-- When the kernel is the closed power-commutator subgroup of the discrete middle
group, the canonical linear map onto it is surjective. -/
theorem classTwoPowerCommutatorLinearMap_surjective
    [TopologicalSpace C] [DiscreteTopology C] [IsTopologicalGroup C]
    (q : C →* V) (ι : B →* C) (hι : Function.Injective ι)
    (hCore : ι.range = ClassFieldTower.ProP.closedPowerCommutator p C)
    (θ : (D × ⋀[R]^2 D) →ₗ[R] A)
    (hPow : ∀ x : C, ι (θ (Additive.ofMul (q x), 0)).toMul = x ^ p)
    (hComm : ∀ x y : C, ι (θ (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q x),
      Additive.ofMul (q y)])).toMul = ⁅x, y⁆) :
    Function.Surjective θ := by
  let f := ι.comp θ.toAddMonoidHom.toMultiplicativeLeft
  have hLe : ClassFieldTower.ProP.closedPowerCommutator p C ≤ f.range := by
    unfold ClassFieldTower.ProP.closedPowerCommutator
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_discrete _)
    apply sup_le
    · rw [ClassFieldTower.ProP.powerSubgroup, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨Multiplicative.ofAdd (Additive.ofMul (q x), 0), hPow x⟩
    · apply Subgroup.commutator_le.mpr
      intro x _ y _
      exact ⟨Multiplicative.ofAdd (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q x),
        Additive.ofMul (q y)]), hComm x y⟩
  intro a
  obtain ⟨z, hz⟩ := hLe (hCore.le ⟨a.toMul, rfl⟩)
  exact ⟨z.toAdd, Additive.toMul.injective (hι hz)⟩

end JannsenWingberg
