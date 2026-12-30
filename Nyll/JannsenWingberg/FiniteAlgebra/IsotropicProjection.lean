/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # The Lagrangian supplied by complementary isotropic images -/

public section

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- If the images of a linear map and its complement are both isotropic, the
first image equals its orthogonal complement for a perfect alternating form. -/
theorem orthogonal_range_eq_of_isotropic_complement
    (b : V ≃ₗ[R] Module.Dual R V) (hb : b.toLinearMap.IsAlt) (P : V →ₗ[R] V)
    (hIso : ∀ x y, b (P x) (P y) = 0)
    (hIsoCompl : ∀ x y, b (x - P x) (y - P y) = 0) :
    orthogonal b.toLinearMap P.range = P.range := by
  ext y
  rw [mem_orthogonal_iff]
  constructor
  · intro hy
    have hPy (x : V) : b (P x) y = 0 := hy (P x) ⟨x, rfl⟩
    have hOrth (x : V) : b x (y - P y) = 0 := by
      have hPx : b (P x) (y - P y) = 0 := by
        rw [map_sub, hPy x, hIso x y, sub_self]
      have hSub : b (x - P x) (y - P y) = b x (y - P y) - b (P x) (y - P y) :=
        DFunLike.congr_fun (b.map_sub x (P x)) (y - P y)
      have hc := hSub.symm.trans (hIsoCompl x y)
      rw [hPx, sub_zero] at hc
      exact hc
    have hz : b (y - P y) = b 0 := by
      ext x
      have hNeg : -b x (y - P y) = b (y - P y) x :=
        LinearMap.BilinForm.IsAlt.neg_eq hb x (y - P y)
      calc
        b (y - P y) x = -b x (y - P y) := hNeg.symm
        _ = 0 := by rw [hOrth x, neg_zero]
        _ = b 0 x := (DFunLike.congr_fun b.map_zero x).symm
    have hFix : y = P y := sub_eq_zero.mp (b.injective hz)
    exact ⟨y, hFix.symm⟩
  · rintro ⟨z, rfl⟩ x ⟨w, rfl⟩
    exact hIso w z

end LinearMap.BilinForm
