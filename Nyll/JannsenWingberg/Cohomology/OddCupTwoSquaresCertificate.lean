/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTwistedUnit

/-! # The central two-squares projection identity -/

public section

open scoped MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

private theorem centralTwoSquares_constraints (η : G →* Rˣ)
    (u d μ ν q : R[G])
    (hμ : ∀ x : R[G], Commute μ x) (hν : ∀ x : R[G], Commute ν x)
    (hSμ : twistedGroupAlgebraStar η μ = μ) (hSν : twistedGroupAlgebraStar η ν = ν)
    (hSu : twistedGroupAlgebraStar η u = u) (hSd : twistedGroupAlgebraStar η d = -d)
    (hud : u * d + d * u = 0) (hsum : μ ^ 2 * u ^ 2 + ν ^ 2 * d ^ 2 = q) :
    let w := μ * u + ν * d
    w * w = q ∧ w * d + d * twistedGroupAlgebraStar η w = 0 := by
  intro w
  have hw : w * w = q := by
    calc
      w * w = μ ^ 2 * u ^ 2 + ν ^ 2 * d ^ 2 + (μ * ν) * (u * d + d * u) := by
        change (μ * u + ν * d) * (μ * u + ν * d) = _
        rw [add_mul, mul_add, mul_add, ← pow_two (μ * u), ← pow_two (ν * d),
          (hμ u).mul_pow, (hν d).mul_pow,
          (hν u).symm.mul_mul_mul_comm μ d, (hμ d).symm.mul_mul_mul_comm ν u,
          ← (hμ ν).eq, mul_add]
        abel
      _ = q := by rw [hsum, hud, mul_zero, add_zero]
  have hSw : twistedGroupAlgebraStar η w = μ * u - ν * d := by
    change twistedGroupAlgebraStar η (μ * u + ν * d) = _
    rw [map_add, twistedGroupAlgebraStar_mul, twistedGroupAlgebraStar_mul, hSμ, hSν, hSu, hSd,
      ← (hμ u).eq, neg_mul, ← (hν d).eq, sub_eq_add_neg]
  have hwd : w * d + d * twistedGroupAlgebraStar η w = 0 := by
    rw [hSw]
    change (μ * u + ν * d) * d + d * (μ * u - ν * d) = 0
    rw [add_mul, mul_sub, ← mul_assoc d μ u, ← mul_assoc d ν d,
      ← (hμ d).eq, ← (hν d).eq]
    simp only [mul_assoc]
    calc
      μ * (u * d) + ν * (d * d) + (μ * (d * u) - ν * (d * d)) =
          μ * (u * d + d * u) := by rw [mul_add]; abel
      _ = 0 := by rw [hud, mul_zero]
  exact ⟨hw, hwd⟩

/-- A central two-squares solution in a self-adjoint and skew-adjoint
anticommuting pair gives the explicit isotropic projectors of the odd block. -/
theorem twistedCupProjector_of_centralTwoSquares (η : G →* Rˣ)
    (u d μ ν : R[G]) (half : R) (hh : half + half = 1)
    (hμ : ∀ x : R[G], Commute μ x) (hν : ∀ x : R[G], Commute ν x)
    (hSμ : twistedGroupAlgebraStar η μ = μ) (hSν : twistedGroupAlgebraStar η ν = ν)
    (hSu : twistedGroupAlgebraStar η u = u) (hSd : twistedGroupAlgebraStar η d = -d)
    (hud : u * d + d * u = 0) (hsum : μ ^ 2 * u ^ 2 + ν ^ 2 * d ^ 2 = 1) :
    let e := half • (1 + (μ * u + ν * d))
    e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d ∧
      e * d * twistedGroupAlgebraStar η e = 0 ∧
      (1 - e) * d * twistedGroupAlgebraStar η (1 - e) = 0 := by
  intro e
  let w := μ * u + ν * d
  obtain ⟨hw, hwd⟩ :=
    centralTwoSquares_constraints η u d μ ν 1 hμ hν hSμ hSν hSu hSd hud hsum
  exact twistedCupProjector_certificate η d w half hh hw hwd

/-- The same two-squares formula works in a fixed central corner, with the
central idempotent as the identity. The output is supported on this factor. -/
theorem twistedCupProjector_of_centralTwoSquares_corner (η : G →* Rˣ)
    (j u d μ ν : R[G]) (half : R) (hh : half + half = 1)
    (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j) (huj : u * j = u) (hdj : d * j = d)
    (hμ : ∀ x : R[G], Commute μ x) (hν : ∀ x : R[G], Commute ν x)
    (hSμ : twistedGroupAlgebraStar η μ = μ) (hSν : twistedGroupAlgebraStar η ν = ν)
    (hSu : twistedGroupAlgebraStar η u = u) (hSd : twistedGroupAlgebraStar η d = -d)
    (hud : u * d + d * u = 0) (hsum : μ ^ 2 * u ^ 2 + ν ^ 2 * d ^ 2 = j) :
    let e := half • (j + (μ * u + ν * d))
    e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  intro e
  let w := μ * u + ν * d
  let S := twistedGroupAlgebraStar η
  obtain ⟨hw, hwd⟩ :=
    centralTwoSquares_constraints η u d μ ν j hμ hν hSμ hSν hSu hSd hud hsum
  change w * w = j at hw
  change w * d + d * S w = 0 at hwd
  have hwj : w * j = w := by
    change (μ * u + ν * d) * j = _
    rw [add_mul, mul_assoc μ, mul_assoc ν, huj, hdj]
  have hjw : j * w = w := (hC w).eq.trans hwj
  have hjd : j * d = d := (hC d).eq.trans hdj
  refine ⟨?_, ?_, ?_⟩
  · change (half • (j + w)) * j = half • (j + w)
    rw [Algebra.smul_mul_assoc, add_mul, hj.eq, hwj]
  · have he : (j + w) * (j + w) = (j + w) + (j + w) := by
      rw [mul_add (j + w) j w, add_mul j w j, add_mul j w w,
        hj.eq, hwj, hjw, hw, add_comm w j]
    change (half • (j + w)) * (half • (j + w)) = half • (j + w)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he, smul_add, ← add_smul, hh, one_smul]
  have hs : S (half • (j + w)) = half • (j + S w) := by
    rw [map_smul, map_add, hSj]
  have hb : (j + w) * d + d * (j + S w) = d + d := by
    rw [add_mul, mul_add, hdj, hjd]
    calc
      d + w * d + (d + d * S w) = d + d + (w * d + d * S w) := by abel
      _ = _ := by rw [hwd, add_zero]
  change (half • (j + w)) * d + d * S (half • (j + w)) = d
  rw [hs, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, hb, smul_add,
    ← add_smul, hh, one_smul]

end JannsenWingberg
