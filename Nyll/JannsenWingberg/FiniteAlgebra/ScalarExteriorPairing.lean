/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ExteriorSquareProd

/-! # The determinant coordinate of the exterior square of the scalar plane -/

public section

namespace JannsenWingberg

open scoped TensorProduct

variable (R : Type*) [CommRing R]

private theorem exteriorScalarPair_eq_zero (x y : R) :
    exteriorPower.ιMulti R 2 ![x, y] = 0 := by
  have h : exteriorPower.ιMulti R 2 ![(1 : R), 1] = 0 :=
    (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![(1 : R), 1] (i := 0) (j := 1) rfl
      (by decide : (0 : Fin 2) ≠ 1)
  calc
    exteriorPower.ιMulti R 2 ![x, y] =
        tensorToExteriorSquare ((x • (1 : R)) ⊗ₜ[R] (y • (1 : R))) := by
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, tensorToExteriorSquare_tmul]
    _ = x • (y • exteriorPower.ιMulti R 2 ![(1 : R), 1]) := by
      rw [TensorProduct.smul_tmul_smul, map_smul, tensorToExteriorSquare_tmul, mul_smul]
    _ = 0 := by rw [h, smul_zero, smul_zero]

private theorem exteriorScalar_eq_zero (v : ⋀[R]^2 R) : v = 0 := by
  have h : (LinearMap.id : (⋀[R]^2 R) →ₗ[R] ⋀[R]^2 R) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    have ha : (![a 0, a 1] : Fin 2 → R) = a := by
      funext i
      fin_cases i <;> rfl
    rw [← ha, LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    exact exteriorScalarPair_eq_zero R _ _
  exact DFunLike.congr_fun h v

/-- The determinant is a linear coordinate on the second exterior power of the
two scalar lines. -/
theorem exists_scalarExteriorSquareEquiv :
    ∃ e : (⋀[R]^2 (R × R)) ≃ₗ[R] R,
      ∀ x y : R × R, e (exteriorPower.ιMulti R 2 ![x, y]) = x.1 * y.2 - y.1 * x.2 := by
  let ρ := Representation.trivial R (PUnit : Type) R
  obtain ⟨w, hw⟩ := exists_exteriorSquareProdEquiv ρ ρ
  let u := TensorProduct.lid R R
  let L : ((⋀[R]^2 R) × (R ⊗[R] R) × (⋀[R]^2 R)) ≃ₗ[R] R :=
    { toFun := fun v => u v.2.1
      invFun := fun z => (0, u.symm z, 0)
      left_inv := fun v => Prod.ext (exteriorScalar_eq_zero R v.1).symm
        (Prod.ext (u.symm_apply_apply _) (exteriorScalar_eq_zero R v.2.2).symm)
      right_inv := u.apply_symm_apply
      map_add' := fun x y => map_add u x.2.1 y.2.1
      map_smul' := fun a x => map_smul u a x.2.1 }
  refine ⟨w.toLinearEquiv.trans L, ?_⟩
  intro x y
  change u ((w (exteriorPower.ιMulti R 2 ![x, y])).2.1) = _
  rw [hw]
  change u (x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2) = _
  exact map_sub u _ _

end JannsenWingberg
