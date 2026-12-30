/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Exterior squares of projective representations -/

public section

namespace JannsenWingberg

open Representation
open scoped MonoidAlgebra TensorProduct

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The representation induced on the second exterior power. -/
@[expose] noncomputable def exteriorSquareRepresentation (ρ : Representation R G V) :
    Representation R G (⋀[R]^2 V) where
  toFun g := exteriorPower.map 2 (ρ g)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp (ρ h) (ρ g)

private theorem pair_update_zero {X : Type*} (x y z : X) :
    Function.update (![x, y]) 0 z = ![z, y] := by
  funext i
  fin_cases i
  · exact Function.update_self 0 z ![x, y]
  · exact Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0) z ![x, y]

private theorem pair_update_one {X : Type*} (x y z : X) :
    Function.update (![x, y]) 1 z = ![x, z] := by
  funext i
  fin_cases i
  · exact Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) z ![x, y]
  · exact Function.update_self 1 z ![x, y]

/-- The canonical linear map from tensors to their exterior-square classes. -/
@[expose] noncomputable def tensorToExteriorSquare : V ⊗[R] V →ₗ[R] ⋀[R]^2 V :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y => exteriorPower.ιMulti R 2 ![x, y])
    (fun x z y => by
      simpa only [pair_update_zero] using
        (exteriorPower.ιMulti R 2).map_update_add ![x, y] 0 x z)
    (fun a x y => by
      simpa only [pair_update_zero] using
        (exteriorPower.ιMulti R 2).map_update_smul ![x, y] 0 a x)
    (fun x y z => by
      simpa only [pair_update_one] using
        (exteriorPower.ιMulti R 2).map_update_add ![x, y] 1 y z)
    (fun a x y => by
      simpa only [pair_update_one] using
        (exteriorPower.ιMulti R 2).map_update_smul ![x, y] 1 a y)

/-- A pure tensor maps to the exterior product of its two factors. -/
theorem tensorToExteriorSquare_tmul (x y : V) :
    tensorToExteriorSquare (R := R) (x ⊗ₜ[R] y) = exteriorPower.ιMulti R 2 ![x, y] :=
  rfl

private noncomputable def alternatingTensor : V [⋀^Fin 2]→ₗ[R] (V ⊗[R] V) where
  toFun v := v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0
  map_update_add' v i x y := by
    fin_cases i
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
  map_update_smul' v i a x := by
    fin_cases i
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        TensorProduct.tmul_smul, smul_sub]
      rfl
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        TensorProduct.tmul_smul, smul_sub]
      rfl
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      change v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0 = 0
      rw [hv, sub_self]
    · change v 1 = v 0 at hv
      change v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0 = 0
      rw [hv, sub_self]
    · exact False.elim (hij rfl)

private theorem alternatingTensorLift_ιMulti (a : R) (v : Fin 2 → V) :
    exteriorPower.alternatingMapLinearEquiv (a • alternatingTensor) (exteriorPower.ιMulti R 2 v) =
      a • (v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0) :=
  (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (a • alternatingTensor) v).trans rfl

private noncomputable def tensorToExteriorSquareIntertwining (ρ : Representation R G V) :
    (ρ.tprod ρ).IntertwiningMap (exteriorSquareRepresentation ρ) :=
  tensorToExteriorSquare.intertwiningMap_of_isIntertwiningMap _ _ fun g z => by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change tensorToExteriorSquare ((ρ.tprod ρ) g (x ⊗ₜ[R] y)) =
        exteriorPower.map 2 (ρ g) (tensorToExteriorSquare (x ⊗ₜ[R] y))
      simp only [tprod_apply, TensorProduct.map_tmul, tensorToExteriorSquare_tmul,
        exteriorPower.map_apply_ιMulti]
      congr 1
      funext i
      fin_cases i <;> rfl
    | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def exteriorSquareToTensorIntertwining (ρ : Representation R G V)
    (a : R) : (exteriorSquareRepresentation ρ).IntertwiningMap (ρ.tprod ρ) where
  toLinearMap := exteriorPower.alternatingMapLinearEquiv (a • alternatingTensor)
  isIntertwining' g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.alternatingMapLinearEquiv (a • alternatingTensor)
        (exteriorPower.map 2 (ρ g) (exteriorPower.ιMulti R 2 v)) =
      (ρ.tprod ρ) g (exteriorPower.alternatingMapLinearEquiv (a • alternatingTensor)
        (exteriorPower.ιMulti R 2 v))
    rw [exteriorPower.map_apply_ιMulti, alternatingTensorLift_ιMulti, alternatingTensorLift_ιMulti]
    simp only [Function.comp_apply, tprod_apply, map_smul, map_sub, TensorProduct.map_tmul]

/-- Over a ring in which two is invertible, the exterior square of a representation that is
projective over the group algebra and free over the base ring is projective over the group
algebra. The section is the antisymmetrization divided by two. -/
theorem projective_exteriorSquare_of_isUnit_two (ρ : Representation R G V) [Finite G]
    [Module.Projective R[G] ρ.asModule] [Module.Free R V] (h2 : IsUnit (2 : R)) :
    Module.Projective R[G] (exteriorSquareRepresentation ρ).asModule := by
  obtain ⟨u, hu⟩ := h2
  let i := exteriorSquareToTensorIntertwining ρ (↑u⁻¹ : R)
  let q := tensorToExteriorSquareIntertwining ρ
  have hqi : q.toLinearMap.comp i.toLinearMap = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change tensorToExteriorSquare
        (exteriorPower.alternatingMapLinearEquiv ((↑u⁻¹ : R) • alternatingTensor)
          (exteriorPower.ιMulti R 2 v)) = exteriorPower.ιMulti R 2 v
    have hv : (![v 0, v 1]) = v := by
      funext j
      fin_cases j <;> rfl
    have hs : (![v 1, v 0]) = v ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext j
      fin_cases j
      · change v 1 = v (Equiv.swap (0 : Fin 2) 1 0)
        rw [Equiv.swap_apply_left]
      · change v 0 = v (Equiv.swap (0 : Fin 2) 1 1)
        rw [Equiv.swap_apply_right]
    rw [alternatingTensorLift_ιMulti]
    simp only [map_smul, map_sub, tensorToExteriorSquare_tmul, hv, hs,
      (exteriorPower.ιMulti R 2).map_swap v (by decide : (0 : Fin 2) ≠ 1)]
    rw [sub_neg_eq_add, ← two_smul R, smul_smul, ← hu, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  let : Module.Projective R[G] (ρ.tprod ρ).asModule := projective_tprod_of_free_right ρ ρ
  exact projective_of_intertwining_retract
    (U₁ := ⋀[R]^2 V) (U₂ := V ⊗[R] V)
    (ρ := exteriorSquareRepresentation ρ) (σ := ρ.tprod ρ) i q
    fun x => DFunLike.congr_fun hqi x

end JannsenWingberg
