/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Abel
public import Nyll.JannsenWingberg.Cohomology.TwistedGroupAlgebra

/-! # Squares and anticommutation of a projected skew group basis -/

public section

open scoped MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

private theorem mul_projected (j : R[G]) (hj : IsIdempotentElem j)
    (hc : ∀ x : R[G], Commute j x) (x y : R[G]) :
    (x * j) * (y * j) = (x * y) * j := by
  rw [mul_assoc x, ← mul_assoc j y, (hc y).eq, mul_assoc y, hj.eq, ← mul_assoc]

private theorem commute_twistedStar_of_commute_all (η : G →* Rˣ) (a : R[G])
    (ha : ∀ x : R[G], Commute a x) (x : R[G]) :
    Commute (twistedGroupAlgebraStar η a) x := by
  let S := twistedGroupAlgebraStar η
  have h := congrArg S (ha (S x)).eq
  change twistedGroupAlgebraStar η (a * S x) = twistedGroupAlgebraStar η (S x * a) at h
  rw [twistedGroupAlgebraStar_mul, twistedGroupAlgebraStar_mul,
    twistedGroupAlgebraStar_involutive η x] at h
  exact h.symm

/-- On a fixed central factor, the square of a projected basis difference is
central if the projected square of the underlying group basis is central. -/
theorem projectedSkewDifference_square_central (η : G →* Rˣ) (g : G) (j : R[G])
    (hj : IsIdempotentElem j) (hc : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hSq : ∀ x : R[G], Commute ((MonoidAlgebra.of R G g) ^ 2 * j) x) :
    let i := MonoidAlgebra.of R G
    let a := (i g - twistedGroupAlgebraStar η (i g)) * j
    ∀ x : R[G], Commute (a * a) x := by
  intro i a x
  let S := twistedGroupAlgebraStar η
  let y := i g * j
  have hSy : S y = S (i g) * j := by
    change twistedGroupAlgebraStar η (i g * j) = _
    rw [twistedGroupAlgebraStar_mul, hSj, (hc (S (i g))).eq]
  have ha : a = y - S y := by
    change (i g - S (i g)) * j = _
    rw [sub_mul, hSy]
  have hYY : ∀ z : R[G], Commute (y * y) z := by
    intro z
    change Commute ((i g * j) * (i g * j)) z
    rw [mul_projected j hj hc, ← pow_two (i g)]
    exact hSq z
  have hSS : Commute (S y * S y) x := by
    have h := commute_twistedStar_of_commute_all η (y * y) hYY x
    rwa [twistedGroupAlgebraStar_mul] at h
  have h1 : i g * S (i g) = (η g : R) • (1 : R[G]) := by
    change MonoidAlgebra.single g 1 * twistedGroupAlgebraStar η (MonoidAlgebra.single g 1) = _
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel,
      one_mul, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  have h2 : S (i g) * i g = (η g : R) • (1 : R[G]) := by
    change twistedGroupAlgebraStar η (MonoidAlgebra.single g 1) * MonoidAlgebra.single g 1 = _
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel,
      mul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  have hMix₁ : y * S y = (η g : R) • j := by
    change (i g * j) * S y = _
    rw [hSy, mul_projected j hj hc, h1, Algebra.smul_mul_assoc, one_mul]
  have hMix₂ : S y * y = (η g : R) • j := by
    change S y * (i g * j) = _
    rw [hSy, mul_projected j hj hc, h2, Algebra.smul_mul_assoc, one_mul]
  have hComm : Commute ((η g : R) • j) x := by
    change ((η g : R) • j) * x = x * ((η g : R) • j)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hc x).eq]
  have hEq : a * a = y * y - (η g : R) • j + (S y * S y - (η g : R) • j) := by
    rw [ha]
    simp only [sub_mul, mul_sub, hMix₁, hMix₂]
    abel
  rw [hEq]
  exact ((hYY x).sub_left hComm).add_left (hSS.sub_left hComm)

/-- Projecting the skew basis difference preserves anticommutation with a
self-adjoint element on a fixed central factor. -/
theorem projectedSkewDifference_anticommutes (η : G →* Rˣ) (g : G) (j u : R[G])
    (hc : ∀ x : R[G], Commute j x) (hSj : twistedGroupAlgebraStar η j = j)
    (hSu : twistedGroupAlgebraStar η u = u)
    (h : u * (MonoidAlgebra.of R G g * j) + (MonoidAlgebra.of R G g * j) * u = 0) :
    let i := MonoidAlgebra.of R G
    let a := (i g - twistedGroupAlgebraStar η (i g)) * j
    u * a + a * u = 0 := by
  intro i a
  let S := twistedGroupAlgebraStar η
  let y := i g * j
  have hSy : S y = S (i g) * j := by
    change twistedGroupAlgebraStar η (i g * j) = _
    rw [twistedGroupAlgebraStar_mul, hSj, (hc (S (i g))).eq]
  have ha : a = y - S y := by
    change (i g - S (i g)) * j = _
    rw [sub_mul, hSy]
  have h₁ : S (u * y) = S y * u := by
    change twistedGroupAlgebraStar η (u * y) = _
    rw [twistedGroupAlgebraStar_mul, hSu]
  have h₂ : S (y * u) = u * S y := by
    change twistedGroupAlgebraStar η (y * u) = _
    rw [twistedGroupAlgebraStar_mul, hSu]
  have h' : S y * u + u * S y = 0 := by
    rw [← h₁, ← h₂, ← map_add, show u * y + y * u = 0 from h, map_zero]
  rw [ha, mul_sub, sub_mul]
  calc
    u * y - u * S y + (y * u - S y * u) =
        (u * y + y * u) - (S y * u + u * S y) := by abel
    _ = 0 := by rw [show u * y + y * u = 0 from h, h', sub_zero]

end JannsenWingberg
