/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The twisted involution of the regular cup form

On a group basis the involution is `g ↦ η(g) g⁻¹`. Its coefficient at the
identity is invariant under the involution. This coefficient pairing detects
a nonzero vector after multiplying by any unit in the group algebra.
-/

public section

noncomputable section

open scoped MonoidAlgebra

namespace JannsenWingberg

open MulOpposite

variable {R G : Type*} [CommRing R] [Group G]

private def twistedInverseBasis (η : G →* Rˣ) : G →* (R[G])ᵐᵒᵖ where
  toFun g := op (MonoidAlgebra.single g⁻¹ (↑(η g) : R))
  map_one' := by
    apply unop_injective
    change MonoidAlgebra.single (1 : G)⁻¹ (↑(η 1) : R) = 1
    rw [inv_one, map_one, Units.val_one, MonoidAlgebra.one_def]
  map_mul' g t := by
    apply unop_injective
    change MonoidAlgebra.single (g * t)⁻¹ (↑(η (g * t)) : R) =
      MonoidAlgebra.single t⁻¹ (↑(η t) : R) * MonoidAlgebra.single g⁻¹ (↑(η g) : R)
    rw [mul_inv_rev, map_mul, Units.val_mul, MonoidAlgebra.single_mul_single,
      mul_comm (↑(η g) : R)]

/-- The linear anti-involution determined by the character-weighted inverse of a group basis. -/
def twistedGroupAlgebraStar (η : G →* Rˣ) : R[G] →ₗ[R] R[G] :=
  ((opLinearEquiv R).symm.toLinearMap).comp
    (MonoidAlgebra.lift R (R[G])ᵐᵒᵖ G (twistedInverseBasis η)).toLinearMap

/-- The twisted involution on a single group-basis term. -/
theorem twistedGroupAlgebraStar_single (η : G →* Rˣ) (g : G) (c : R) :
    twistedGroupAlgebraStar η (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g⁻¹ (c * (η g : R)) := by
  change unop (MonoidAlgebra.lift R (R[G])ᵐᵒᵖ G (twistedInverseBasis η)
    (MonoidAlgebra.single g c)) = _
  rw [MonoidAlgebra.lift_single]
  change c • MonoidAlgebra.single g⁻¹ (↑(η g) : R) = _
  rw [MonoidAlgebra.smul_single']

/-- The twisted involution reverses products. -/
theorem twistedGroupAlgebraStar_mul (η : G →* Rˣ) (x y : R[G]) :
    twistedGroupAlgebraStar η (x * y) =
      twistedGroupAlgebraStar η y * twistedGroupAlgebraStar η x := by
  change unop ((MonoidAlgebra.lift R (R[G])ᵐᵒᵖ G (twistedInverseBasis η)) (x * y)) = _
  rw [map_mul, unop_mul]
  rfl

/-- The twisted inverse of the twisted inverse is the original group-ring element. -/
theorem twistedGroupAlgebraStar_involutive (η : G →* Rˣ) :
    Function.Involutive (twistedGroupAlgebraStar η) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r =>
    rw [twistedGroupAlgebraStar_single, twistedGroupAlgebraStar_single, inv_inv, map_inv,
      mul_assoc, Units.mul_inv, mul_one]

/-- The coefficient at the identity is invariant under the twisted involution. -/
theorem twistedGroupAlgebraStar_coeff_one (η : G →* Rˣ) (x : R[G]) :
    (twistedGroupAlgebraStar η x).coeff 1 = x.coeff 1 := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add x y hx hy => simp only [map_add, MonoidAlgebra.coeff_add, add_apply, hx, hy]
  | single g r =>
    rw [twistedGroupAlgebraStar_single]
    by_cases hg : g = 1
    · rw [hg, inv_one, map_one η, Units.val_one, mul_one]
    · have hgi : g⁻¹ ≠ 1 := fun h => hg (inv_eq_one.mp h)
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' hgi,
        Finsupp.single_eq_of_ne' hg]

/-- Multiplication by a unit followed by the twisted coefficient pairing has zero
left radical on the regular group-algebra module. -/
theorem eq_zero_of_twistedGroupAlgebra_pairing (η : G →* Rˣ) (d x : R[G])
    (hd : IsUnit d)
    (hx : ∀ y : R[G], (x * d * twistedGroupAlgebraStar η y).coeff 1 = 0) : x = 0 := by
  have hxd : x * d = 0 := by
    ext g
    change (x * d).coeff g = 0
    have he := hx (MonoidAlgebra.single g (↑(η g)⁻¹ : R))
    rw [twistedGroupAlgebraStar_single, Units.inv_mul, MonoidAlgebra.coeff_mul_single_apply,
      inv_inv, one_mul, mul_one] at he
    exact he
  obtain ⟨u, rfl⟩ := hd
  calc
    x = (x * (u : R[G])) * (↑u⁻¹ : R[G]) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [hxd, zero_mul]

end JannsenWingberg
