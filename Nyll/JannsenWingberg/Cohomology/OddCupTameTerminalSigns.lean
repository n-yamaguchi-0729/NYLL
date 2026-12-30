/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TwistedGroupAlgebra

/-! # The two signs on the terminal corner of the odd auxiliary word -/

public section

open scoped MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

/-- The terminal signs depend only on the actual square and character relations.
This keeps the Frobenius value and the signed inertia exponents unrestricted. -/
theorem oddCup_terminalSign_identities_of_squares (η : G →* Rˣ) (u w z : G)
    (H : Rˣ) (c : R) (E : R[G]) (hE : ∀ x : R[G], E * x = x * E)
    (hηW : (η w : R) = c * (H : R)) (hηZ : (η z : R) = -(H : R)) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let D := (↑H⁻¹ : R) • i u
    i u ^ 2 * E = ((H : R) ^ 2) • E →
    i w ^ 2 * E = c • (i u * E) →
    i z ^ 2 * E = i u * E →
    D ^ 2 * E = E ∧
      twistedGroupAlgebraStar η (i w) * E = D * i w * E ∧
      twistedGroupAlgebraStar η (i z) * E = -(D * i z * E) := by
  intro i D hU hW hZ
  let h : R := H
  let r : R := ↑H⁻¹
  have hr : r * h = 1 := Units.inv_mul H
  have hD : D = r • i u := rfl
  have hD2 : D ^ 2 * E = E := by
    rw [hD, smul_pow, Algebra.smul_mul_assoc, hU, smul_smul, ← mul_pow, hr,
      one_pow, one_smul]
  have hStar (g : G) :
      twistedGroupAlgebraStar η (i g) * E = (η g : R) • (i g⁻¹ * E) := by
    rw [← Algebra.smul_mul_assoc]
    congr 1
    change twistedGroupAlgebraStar η (MonoidAlgebra.single g (1 : R)) =
      (η g : R) • MonoidAlgebra.single g⁻¹ 1
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.smul_single', mul_one]
  have hCoeff (g : G) (c : R) (hg : i g ^ 2 * E = c • (i u * E)) :
      D * i g * E = (c * h) • (i g⁻¹ * E) := by
    have hs : D * (i g ^ 2 * E) = (c * h) • E := by
      rw [hg, hD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc, ← pow_two,
        hU, smul_smul, smul_smul, pow_two h, mul_assoc c r, ← mul_assoc r, hr, one_mul]
    calc
      D * i g * E = (D * i g * E) * (i g * i g⁻¹) := by
        rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = (D * (i g ^ 2 * E)) * i g⁻¹ := by
        rw [← mul_assoc (D * i g * E), mul_assoc (D * i g) E (i g), hE (i g),
          ← mul_assoc (D * i g) (i g) E, mul_assoc D (i g) (i g), ← pow_two,
          mul_assoc D (i g ^ 2) E]
      _ = (c * h) • (i g⁻¹ * E) := by rw [hs, Algebra.smul_mul_assoc, hE]
  refine ⟨hD2, ?_, ?_⟩
  · rw [hStar, hηW, hCoeff w c hW]
  · rw [hStar, hηZ, hCoeff z 1 (hZ.trans (one_smul R _).symm), one_mul, neg_smul]

/-- The original adjacent-exponent formula is the same terminal-sign construction. -/
theorem oddCup_terminalSign_identities (η : G →* Rˣ) (s t : G) (a : ℕ)
    (ha : (η t) ^ a = -1) (E : R[G]) (hE : ∀ x : R[G], E * x = x * E) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let u := t ^ (2 * (a + 1))
    let w := s * t ^ (a + 1)
    let z := t ^ (a + 1)
    let D := (↑(η t)⁻¹ : R) • i u
    i u ^ 2 * E = ((η t : R) ^ 2) • E →
    i w ^ 2 * E = (-(η s : R)) • (i u * E) →
    D ^ 2 * E = E ∧
      twistedGroupAlgebraStar η (i w) * E = D * i w * E ∧
      twistedGroupAlgebraStar η (i z) * E = -(D * i z * E) := by
  intro i u w z D hU hW
  have hZ : i z ^ 2 * E = (1 : R) • (i u * E) := by
    rw [one_smul, ← map_pow]
    change i ((t ^ (a + 1)) ^ 2) * E = i (t ^ (2 * (a + 1))) * E
    rw [← pow_mul, Nat.mul_comm (a + 1)]
  have hηZ : (η z : R) = -(η t : R) := by
    have he : η z = -(η t) := by
      change η (t ^ (a + 1)) = _
      rw [map_pow, pow_succ, ha, neg_one_mul]
    exact congrArg Units.val he
  have hηW : (η w : R) = -(η s : R) * (η t : R) := by
    have he : η w = -(η s * η t) := by
      change η (s * t ^ (a + 1)) = _
      rw [map_mul, map_pow, pow_succ, ha, neg_one_mul, mul_neg]
    change (η w : R) = -(η s : R) * (η t : R)
    rw [he, Units.val_neg, Units.val_mul, neg_mul]
  exact oddCup_terminalSign_identities_of_squares η u w z (η t) (-(η s : R))
    E hE hηW hηZ hU hW (by simpa only [one_smul] using hZ)

end JannsenWingberg
