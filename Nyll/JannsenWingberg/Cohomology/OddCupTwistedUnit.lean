/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupProjector
public import Nyll.JannsenWingberg.Cohomology.TwistedGroupAlgebra

/-! # The skew group element on the complementary corner of its projector -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

/-- The difference of a finite-order group basis vector and its twisted adjoint
vanishes on its averaging projector. Off the projector the weighted geometric
sum, followed by the inverse twisted basis vector, gives its inverse on both sides. -/
theorem twistedBasisDifference_inverse_off_projector (η : G →* Rˣ) (u : G)
    (n : ℕ) (w : R) (hu : u ^ n = 1) (hw : w * (n : R) = 1) :
    let θ := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    let T := w • ∑ j ∈ Finset.range n, j • θ ^ j
    let g := MonoidAlgebra.single u (1 : R)
    let d := g - twistedGroupAlgebraStar η g
    let v := ((1 - E) * T) * MonoidAlgebra.single u (↑(η u)⁻¹ : R)
    E * E = E ∧ d * E = 0 ∧ E * d = 0 ∧ d * v = 1 - E ∧ v * d = 1 - E := by
  intro θ E T g d v
  let L := MonoidAlgebra.single u⁻¹ (↑(η u) : R)
  let M := MonoidAlgebra.single u (↑(η u)⁻¹ : R)
  have hLM : L * M = 1 := by
    change MonoidAlgebra.single u⁻¹ (↑(η u) : R) *
      MonoidAlgebra.single u (↑(η u)⁻¹ : R) = 1
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, Units.mul_inv, MonoidAlgebra.one_def]
  have hML : M * L = 1 := by
    change MonoidAlgebra.single u (↑(η u)⁻¹ : R) *
      MonoidAlgebra.single u⁻¹ (↑(η u) : R) = 1
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, Units.inv_mul, MonoidAlgebra.one_def]
  have hLθ : L * θ = g := by
    change MonoidAlgebra.single u⁻¹ (↑(η u) : R) *
      MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R) = MonoidAlgebra.single u 1
    rw [MonoidAlgebra.single_mul_single, pow_two, ← mul_assoc, inv_mul_cancel, one_mul,
      Units.mul_inv]
  have hθL : θ * L = g := by
    change MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R) *
      MonoidAlgebra.single u⁻¹ (↑(η u) : R) = MonoidAlgebra.single u 1
    rw [MonoidAlgebra.single_mul_single, pow_two, mul_assoc, mul_inv_cancel, mul_one,
      Units.inv_mul]
  have hComm : Commute L θ := hLθ.trans hθL.symm
  have hd : d = L * (θ - 1) := by
    change g - twistedGroupAlgebraStar η (MonoidAlgebra.single u 1) = L * (θ - 1)
    rw [twistedGroupAlgebraStar_single, one_mul, mul_sub, hLθ, mul_one]
  have hθ : θ ^ n = 1 := by
    have hu₂ : (u ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]
    have hη : (η u) ^ n = 1 := by rw [← map_pow, hu, map_one]
    change (MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)) ^ n = 1
    rw [MonoidAlgebra.single_pow, hu₂, ← Units.val_pow_eq_pow_val, inv_pow, hη,
      inv_one, Units.val_one, MonoidAlgebra.one_def]
  obtain ⟨hEE, hθE, hEθ, _, _, hθC, hCθ⟩ :=
    inverse_off_averagingProjector θ n w hθ hw
  have hLE : L * E = E * L := by
    change L * (w • ∑ j ∈ Finset.range n, θ ^ j) =
      (w • ∑ j ∈ Finset.range n, θ ^ j) * L
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    apply congrArg (w • ·)
    exact Finset.sum_congr rfl (fun j _ => (hComm.pow_right j).eq)
  have hLC : L * (1 - E) = (1 - E) * L := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hLE]
  let C := (1 - E) * T
  refine ⟨hEE, ?_, ?_, ?_, ?_⟩
  · rw [hd, mul_assoc, hθE, mul_zero]
  · rw [hd, ← mul_assoc, ← hLE, mul_assoc, hEθ, mul_zero]
  · change d * (C * M) = 1 - E
    rw [hd]
    calc
      (L * (θ - 1)) * (C * M) = (L * ((θ - 1) * C)) * M := by simp only [mul_assoc]
      _ = ((1 - E) * L) * M := by rw [hθC, hLC]
      _ = 1 - E := by rw [mul_assoc, hLM, mul_one]
  · change (C * M) * d = 1 - E
    rw [hd]
    calc
      (C * M) * (L * (θ - 1)) = C * ((M * L) * (θ - 1)) := by simp only [mul_assoc]
      _ = 1 - E := by rw [hML, one_mul, hCθ]

private theorem twistedGroupAlgebraStar_pow' (η : G →* Rˣ) (x : R[G]) (k : ℕ) :
    twistedGroupAlgebraStar η (x ^ k) = (twistedGroupAlgebraStar η x) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one,
      map_one, Units.val_one, mul_one]
  | succ k ih =>
    rw [pow_succ, twistedGroupAlgebraStar_mul, ih, pow_succ']

/-- The cyclic averaging projector for a character-weighted basis element is self-adjoint. -/
theorem twistedBasisProjector_selfAdjoint (η : G →* Rˣ) (u : G)
    (n : ℕ) (w : R) (hu : u ^ n = 1) (hw : w * (n : R) = 1) :
    let θ := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    twistedGroupAlgebraStar η E = E := by
  intro θ E
  let S := twistedGroupAlgebraStar η
  have hθ : θ ^ n = 1 := by
    have hu₂ : (u ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]
    have hη : (η u) ^ n = 1 := by rw [← map_pow, hu, map_one]
    change (MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)) ^ n = 1
    rw [MonoidAlgebra.single_pow, hu₂, ← Units.val_pow_eq_pow_val, inv_pow, hη,
      inv_one, Units.val_one, MonoidAlgebra.one_def]
  have hSθ : S θ = MonoidAlgebra.single (u ^ 2)⁻¹ (↑(η u) : R) := by
    change twistedGroupAlgebraStar η (MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)) = _
    rw [twistedGroupAlgebraStar_single, map_pow, Units.val_pow_eq_pow_val,
      pow_two (↑(η u) : R), ← mul_assoc, Units.inv_mul, one_mul]
  have hInv : S θ * θ = 1 := by
    change S θ * MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R) = 1
    rw [hSθ, MonoidAlgebra.single_mul_single, inv_mul_cancel, Units.mul_inv,
      MonoidAlgebra.one_def]
  have hfixed : θ * E = E :=
    sub_eq_zero.mp (by
      simpa only [sub_mul, one_mul] using (inverse_off_averagingProjector θ n w hθ hw).2.1)
  have hfixedS : (S θ) * E = E := by
    calc
      S θ * E = S θ * (θ * E) := by rw [hfixed]
      _ = E := by rw [← mul_assoc, hInv, one_mul]
  have hright : S E * θ = S E := by
    have ht := congrArg S hfixed
    change twistedGroupAlgebraStar η (θ * E) = S E at ht
    rw [twistedGroupAlgebraStar_mul] at ht
    calc
      S E * θ = (S E * S θ) * θ := by rw [ht]
      _ = S E := by rw [mul_assoc, hInv, mul_one]
  have hpowS (j : ℕ) : (S θ) ^ j * E = E := by
    induction j with
    | zero => rw [pow_zero, one_mul]
    | succ j ih => rw [pow_succ', mul_assoc, ih, hfixedS]
  have hpow (j : ℕ) : S E * θ ^ j = S E := by
    induction j with
    | zero => rw [pow_zero, mul_one]
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, hright]
  have hleft : S E * E = E := by
    have hSE : S E = w • ∑ j ∈ Finset.range n, (S θ) ^ j := by
      change twistedGroupAlgebraStar η (w • ∑ j ∈ Finset.range n, θ ^ j) = _
      rw [map_smul, map_sum]
      simp only [twistedGroupAlgebraStar_pow']
      rfl
    rw [hSE, Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [hpowS, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hw, one_smul]
  have hr : S E * E = S E := by
    change S E * (w • ∑ j ∈ Finset.range n, θ ^ j) = _
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    simp only [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hw, one_smul]
  exact hr.symm.trans hleft

/-- The explicit `(1 + w)/2` certificate gives the idempotent and the
two isotropic corners of the twisted group-algebra form. -/
theorem twistedCupProjector_certificate (η : G →* Rˣ) (d w : R[G]) (half : R)
    (hh : half + half = 1) (hw : w * w = 1)
    (hwd : w * d + d * twistedGroupAlgebraStar η w = 0) :
    let e := half • (1 + w)
    e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d ∧
      e * d * twistedGroupAlgebraStar η e = 0 ∧
      (1 - e) * d * twistedGroupAlgebraStar η (1 - e) = 0 := by
  intro e
  let S := twistedGroupAlgebraStar η
  have hs₁ : S 1 = 1 := by
    exact twistedGroupAlgebraStar_pow' η w 0
  have he : e * e = e := by
    have h : (1 + w) * (1 + w) = (1 + w) + (1 + w) := by
      simp only [mul_add, add_mul, one_mul, mul_one, hw, add_comm w 1]
    change (half • (1 + w)) * (half • (1 + w)) = half • (1 + w)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, smul_add, ← add_smul, hh, one_smul]
  have hb : e * d + d * S e = d := by
    have hS : S (half • (1 + w)) = half • (1 + S w) := by
      rw [map_smul, map_add, hs₁]
    have hp : (1 + w) * d + d * (1 + S w) = d + d := by
      rw [add_mul, mul_add, one_mul, mul_one]
      calc
        d + w * d + (d + d * S w) = d + d + (w * d + d * S w) := by abel
        _ = _ := by rw [hwd, add_zero]
    change (half • (1 + w)) * d + d * S (half • (1 + w)) = d
    rw [hS, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, hp, smul_add,
      ← add_smul, hh, one_smul]
  have hSe : S e * S e = S e := by
    have h := congrArg S he
    change twistedGroupAlgebraStar η (e * e) = S e at h
    rwa [twistedGroupAlgebraStar_mul] at h
  have hi : e * d * S e = 0 := by
    have h := congrArg (· * S e) hb
    rw [add_mul, mul_assoc d, hSe] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  refine ⟨he, hb, hi, ?_⟩
  change (1 - e) * d * S (1 - e) = 0
  rw [map_sub, hs₁, mul_sub, mul_one, sub_mul, one_mul, sub_mul, hi, sub_zero,
    ← sub_add_eq_sub_sub, hb, sub_self]

end JannsenWingberg
