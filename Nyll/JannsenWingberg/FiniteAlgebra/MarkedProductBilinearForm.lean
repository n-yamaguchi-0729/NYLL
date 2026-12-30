/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-! # An alternating form in fixed marked product coordinates -/

public section

namespace JannsenWingberg

variable {R H V : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V]

/-- A normalized marked plane orthogonal to the third coordinate gives the
full alternating-form formula in the same product chart. No perfection or
equivariance is required for this calculation. -/
theorem markedProductBilinearForm_eq
    (E : H ≃ₗ[R] (R × R × V)) (b : LinearMap.BilinForm R H) (hb : b.IsAlt)
    (hνw : b (E.symm (1, 0, 0)) (E.symm (0, 1, 0)) = -1)
    (hνr : ∀ v : V, b (E.symm (1, 0, 0)) (E.symm (0, 0, v)) = 0)
    (hwr : ∀ v : V, b (E.symm (0, 1, 0)) (E.symm (0, 0, v)) = 0)
    (x y : H) :
    b x y = (E x).2.1 * (E y).1 - (E x).1 * (E y).2.1 +
      b (E.symm (0, 0, (E x).2.2)) (E.symm (0, 0, (E y).2.2)) := by
  let ν := E.symm (1, 0, 0)
  let w := E.symm (0, 1, 0)
  let r (v : V) := E.symm (0, 0, v)
  change b ν w = -1 at hνw
  change ∀ v, b ν (r v) = 0 at hνr
  change ∀ v, b w (r v) = 0 at hwr
  have hCoordinates (z : R × R × V) :
      z = z.1 • (1, 0, 0) + z.2.1 • (0, 1, 0) + (0, 0, z.2.2) := by
    apply Prod.ext
    · change z.1 = z.1 * 1 + z.2.1 * 0 + 0
      rw [mul_one, mul_zero, add_zero, add_zero]
    · apply Prod.ext
      · change z.2.1 = z.1 * 0 + z.2.1 * 1 + 0
        rw [mul_zero, mul_one, zero_add, add_zero]
      · change z.2.2 = z.1 • (0 : V) + z.2.1 • 0 + z.2.2
        rw [smul_zero, smul_zero, zero_add, zero_add]
  have hSplit (z : H) : z = (E z).1 • ν + (E z).2.1 • w + r (E z).2.2 := by
    calc
      z = E.symm (E z) := (E.symm_apply_apply z).symm
      _ = E.symm ((E z).1 • (1, 0, 0) + (E z).2.1 • (0, 1, 0) +
          (0, 0, (E z).2.2)) := congrArg E.symm (hCoordinates (E z))
      _ = (E z).1 • ν + (E z).2.1 • w + r (E z).2.2 := by
        simp only [map_add, map_smul]
        rfl
  have hwν : b w ν = 1 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hb ν w).symm.trans
      ((congrArg Neg.neg hνw).trans (neg_neg (1 : R)))
  have hrν (v : V) : b (r v) ν = 0 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hb ν (r v)).symm.trans (by rw [hνr, neg_zero])
  have hrw (v : V) : b (r v) w = 0 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hb w (r v)).symm.trans (by rw [hwr, neg_zero])
  have hνν : b ν ν = 0 := LinearMap.BilinForm.IsAlt.self_eq_zero hb ν
  have hww : b w w = 0 := LinearMap.BilinForm.IsAlt.self_eq_zero hb w
  calc
    b x y = b ((E x).1 • ν + (E x).2.1 • w + r (E x).2.2)
        ((E y).1 • ν + (E y).2.1 • w + r (E y).2.2) :=
      congrArg₂ (fun z t => b z t) (hSplit x) (hSplit y)
    _ = (E x).2.1 * (E y).1 - (E x).1 * (E y).2.1 +
        b (E.symm (0, 0, (E x).2.2)) (E.symm (0, 0, (E y).2.2)) := by
      change _ = (E x).2.1 * (E y).1 - (E x).1 * (E y).2.1 +
        b (r (E x).2.2) (r (E y).2.2)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hνw, hwν, hνr, hwr, hrν, hrw, hνν, hww, smul_eq_mul, mul_zero, mul_one,
        add_zero, zero_add]
      ring

end JannsenWingberg
