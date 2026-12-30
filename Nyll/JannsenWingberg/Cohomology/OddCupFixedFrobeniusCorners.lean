/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTwistedUnit
import Mathlib.Tactic.NoncommRing

/-! # The two Frobenius signs on a fixed central inertia factor -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

/-- Split a fixed central factor into the (+1) and (-1) eigencorners
of the character-normalized Frobenius square and the remaining corner.
On the latter the difference between the square and its inverse is a unit in that corner. -/
theorem oddCup_fixedWeightedFrobeniusCorners (η : G →* Rˣ) (s : G)
    (j : R[G]) (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (n : ℕ) (hn : 0 < n) (w : R) (hs : s ^ n = 1) (hw : w * (n : R) = 1)
    (hZC : ∀ x : R[G],
      Commute (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R) * j) x) :
    let z := MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
    let E := w • ∑ l ∈ Finset.range n, z ^ l
    let F := w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l
    let jp := E * j
    let jm := (F - E) * j
    let jr := (1 - F) * j
    jp + jm + jr = j ∧
    (∀ k ∈ [jp, jm, jr], IsIdempotentElem k ∧ k * j = k ∧
      twistedGroupAlgebraStar η k = k ∧ ∀ x : R[G], Commute k x) ∧
    jp * jm = 0 ∧ jp * jr = 0 ∧ jm * jr = 0 ∧
    z * jp = jp ∧ z * jm = -jm ∧
    (∀ x : R[G], Commute ((z - MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R)) * jr) x) ∧
    IsUnit ((z - MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R)) * jr + (1 - jr)) := by
  intro z E F jp jm jr
  let S := twistedGroupAlgebraStar η
  let zi := MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R)
  have hsn : (s ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hs, one_pow]
  have hηn : (η s) ^ n = 1 := by rw [← map_pow, hs, map_one]
  have hzn : z ^ n = 1 := by
    change (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)) ^ n = 1
    rw [MonoidAlgebra.single_pow, hsn, ← Units.val_pow_eq_pow_val, inv_pow, hηn,
      inv_one, Units.val_one, MonoidAlgebra.one_def]
  have hz₂n : (z ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hzn, one_pow]
  let T₁ : R[G] := w • ∑ l ∈ Finset.range n, l • z ^ l
  let T₂ : R[G] := w • ∑ l ∈ Finset.range n, l • (z ^ 2) ^ l
  obtain ⟨hEE, hzE₀, hEz₀, _, hT₁, _, _⟩ := inverse_off_averagingProjector z n w hzn hw
  obtain ⟨hFF, hzF₀, _, hT₂, _, _, _⟩ := inverse_off_averagingProjector (z ^ 2) n w hz₂n hw
  have hzE : z * E = E := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hzE₀)
  have hEz : E * z = E := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hEz₀)
  have hzF : z ^ 2 * F = F := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hzF₀)
  have hTeq : T₁ * (z - 1) = 1 - E := hT₁
  have hTfeq : (z ^ 2 - 1) * T₂ = 1 - F := hT₂
  have hz₂E : z ^ 2 * E = E := by rw [pow_two, mul_assoc, hzE, hzE]
  have hEz₂ : E * z ^ 2 = E := by rw [pow_two, ← mul_assoc, hEz, hEz]
  have hFE : F * E = E := by
    have hpow (l : ℕ) : (z ^ 2) ^ l * E = E := by
      induction l with
      | zero => rw [pow_zero, one_mul]
      | succ l ih => rw [pow_succ', mul_assoc, ih, hz₂E]
    change (w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l) * E = E
    simp only [Algebra.smul_mul_assoc, Finset.sum_mul, hpow, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, hw, one_smul]
  have hEF : E * F = E := by
    have hpow (l : ℕ) : E * (z ^ 2) ^ l = E := by
      induction l with
      | zero => rw [pow_zero, mul_one]
      | succ l ih => rw [pow_succ, ← mul_assoc, ih, hEz₂]
    change E * (w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l) = E
    simp only [Algebra.mul_smul_comm, Finset.mul_sum, hpow, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, hw, one_smul]
  have hCorner (x y : R[G]) : (x * j) * (y * j) = (x * y) * j := by
    rw [mul_assoc x, ← mul_assoc j, (hC y).eq, mul_assoc y, hj.eq, ← mul_assoc]
  have hPowC (l : ℕ) (x : R[G]) : Commute (z ^ l * j) x := by
    induction l with
    | zero => rw [pow_zero, one_mul]; exact hC x
    | succ l ih => rw [pow_succ, ← hCorner]; exact ih.mul_left (hZC x)
  have hEC (x : R[G]) : Commute (E * j) x := by
    change (E * j) * x = x * (E * j)
    change ((w • ∑ l ∈ Finset.range n, z ^ l) * j) * x =
      x * ((w • ∑ l ∈ Finset.range n, z ^ l) * j)
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact congrArg (w • ·) (Finset.sum_congr rfl (fun l _ => (hPowC l x).eq))
  have hFC (x : R[G]) : Commute (F * j) x := by
    change (F * j) * x = x * (F * j)
    change ((w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l) * j) * x =
      x * ((w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l) * j)
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact congrArg (w • ·) (Finset.sum_congr rfl (fun l _ => by
      rw [← pow_mul]; exact (hPowC _ x).eq))
  have hSE : S E = E := twistedBasisProjector_selfAdjoint η s n w hs hw
  have hSF : S F = F := by
    have h := twistedBasisProjector_selfAdjoint η (s ^ 2) n w hsn hw
    have hz₂ : MonoidAlgebra.single ((s ^ 2) ^ 2) (↑(η (s ^ 2))⁻¹ : R) = z ^ 2 := by
      change MonoidAlgebra.single ((s ^ 2) ^ 2) (↑(η (s ^ 2))⁻¹ : R) =
        (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)) ^ 2
      rw [MonoidAlgebra.single_pow, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
    simpa only [hz₂] using h
  have hSOne : S 1 = 1 := by
    change twistedGroupAlgebraStar η 1 = 1
    rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
      Units.val_one, mul_one]
  have hSAll (a : R[G]) (ha : S a = a) : S (a * j) = a * j := by
    change twistedGroupAlgebraStar η (a * j) = _
    rw [twistedGroupAlgebraStar_mul, show twistedGroupAlgebraStar η j = j from hSj,
      show twistedGroupAlgebraStar η a = a from ha, (hC a).eq]
  have hsum : jp + jm + jr = j := by
    change E * j + (F - E) * j + (1 - F) * j = j
    rw [← add_mul, ← add_mul, show E + (F - E) + (1 - F) = 1 by abel, one_mul]
  have hp : IsIdempotentElem jp := by
    change (E * j) * (E * j) = E * j
    rw [hCorner, hEE]
  have hm : IsIdempotentElem jm := by
    change ((F - E) * j) * ((F - E) * j) = (F - E) * j
    rw [hCorner, sub_mul, mul_sub F, mul_sub E, hFF, hFE, hEF, hEE, sub_self, sub_zero]
  have hr : IsIdempotentElem jr := by
    change ((1 - F) * j) * ((1 - F) * j) = (1 - F) * j
    rw [hCorner, sub_mul, mul_sub F, one_mul, mul_one, hFF, sub_self, sub_zero]
  have hpj : jp * j = jp := by change (E * j) * j = _; rw [mul_assoc, hj.eq]
  have hmj : jm * j = jm := by change ((F - E) * j) * j = _; rw [mul_assoc, hj.eq]
  have hrj : jr * j = jr := by change ((1 - F) * j) * j = _; rw [mul_assoc, hj.eq]
  have hmC (x : R[G]) : Commute jm x := by
    change Commute ((F - E) * j) x
    rw [sub_mul]
    exact (hFC x).sub_left (hEC x)
  have hrC (x : R[G]) : Commute jr x := by
    change Commute ((1 - F) * j) x
    rw [sub_mul, one_mul]
    exact (hC x).sub_left (hFC x)
  have hpm : jp * jm = 0 := by
    change (E * j) * ((F - E) * j) = 0
    rw [hCorner, mul_sub, hEF, hEE, sub_self, zero_mul]
  have hpr : jp * jr = 0 := by
    change (E * j) * ((1 - F) * j) = 0
    rw [hCorner, mul_sub, mul_one, hEF, sub_self, zero_mul]
  have hmr : jm * jr = 0 := by
    change ((F - E) * j) * ((1 - F) * j) = 0
    rw [hCorner, mul_sub, mul_one, sub_mul F E F, hFF, hEF, sub_self, zero_mul]
  have hPz : z * jp = jp := by change z * (E * j) = _; rw [← mul_assoc, hzE]
  have hmz₂ : (z ^ 2 - 1) * (F - E) = 0 := by
    rw [sub_mul, one_mul, mul_sub, hzF, hz₂E, sub_self]
  have hEm : E * (F - E) = 0 := by rw [mul_sub, hEF, hEE, sub_self]
  have hMz : (z + 1) * (F - E) = 0 := by
    calc
      (z + 1) * (F - E) = (1 - E) * ((z + 1) * (F - E)) := by
        rw [sub_mul, one_mul, ← mul_assoc E, mul_add, hEz, mul_one, ← two_mul,
          mul_assoc, hEm, mul_zero, sub_zero]
      _ = T₁ * ((z - 1) * (z + 1)) * (F - E) := by rw [← hTeq]; simp only [mul_assoc]
      _ = 0 := by
        rw [show (z - 1) * (z + 1) = z ^ 2 - 1 by noncomm_ring, mul_assoc, hmz₂, mul_zero]
  have hMneg : z * jm = -jm := by
    have h := congrArg (· * j) hMz
    rw [add_mul, one_mul, add_mul, mul_assoc, zero_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hziZ : zi * z = 1 := by
    change MonoidAlgebra.single (s ^ 2)⁻¹ (↑(η s) : R) *
      MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R) = 1
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, Units.mul_inv,
      MonoidAlgebra.one_def]
  have hziPow : zi = z ^ (n - 1) := by
    calc
      zi = zi * 1 := (mul_one _).symm
      _ = zi * (z * z ^ (n - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hn), hzn]
      _ = z ^ (n - 1) := by rw [← mul_assoc, hziZ, one_mul]
  let a := (z - zi) * jr
  let b := (z * T₂) * jr
  have hAj : a * jr = a := by change ((z - zi) * jr) * jr = _; rw [mul_assoc, hr.eq]
  have hBj : b * jr = b := by change ((z * T₂) * jr) * jr = _; rw [mul_assoc, hr.eq]
  have hAC (x : R[G]) : Commute a x := by
    have hk (l : ℕ) : Commute (z ^ l * jr) x := by
      have hjr : j * jr = jr := (hC jr).eq.trans hrj
      have hh : (z ^ l * j) * jr = z ^ l * jr := by rw [mul_assoc, hjr]
      exact hh ▸ (hPowC l x).mul_left (hrC x)
    have h1 : Commute (z * jr) x := by simpa only [pow_one] using hk 1
    change Commute ((z - zi) * jr) x
    rw [sub_mul, hziPow]
    exact h1.sub_left (hk (n - 1))
  have hab : a * b = jr := by
    have hMove (x y : R[G]) : (x * jr) * (y * jr) = (x * y) * jr := by
      rw [mul_assoc x, ← mul_assoc jr, (hrC y).eq, mul_assoc y, hr.eq, ← mul_assoc]
    change (((z - zi) * jr) * ((z * T₂) * jr)) = jr
    rw [hMove, show (z - zi) * (z * T₂) = ((z - zi) * z) * T₂ by rw [mul_assoc],
      sub_mul, ← pow_two, hziZ, hTfeq]
    change (1 - F) * ((1 - F) * j) = jr
    rw [← mul_assoc]
    congr 1
    rw [sub_mul, one_mul, mul_sub F, mul_one, hFF, sub_self, sub_zero]
  have hUnit : IsUnit (a + (1 - jr)) := by
    have hc : a * (1 - jr) = 0 := by rw [mul_sub, mul_one, hAj, sub_self]
    have hd : (1 - jr) * b = 0 := by rw [sub_mul, one_mul, (hrC b).eq, hBj, sub_self]
    have he : (1 - jr) * (1 - jr) = 1 - jr := by
      rw [sub_mul, one_mul, mul_sub jr, mul_one, hr.eq, sub_self, sub_zero]
    have hInv : (a + (1 - jr)) * (b + (1 - jr)) = 1 := by
      rw [add_mul, mul_add a, mul_add (1 - jr), hab, hc, hd, he, add_zero, zero_add]
      exact add_sub_cancel jr 1
    have hc' : ∀ x : R[G], Commute (a + (1 - jr)) x := fun x =>
      (hAC x).add_left ((Commute.one_left x).sub_left (hrC x))
    exact ⟨⟨_, _, hInv, ((hc' _).eq.symm).trans hInv⟩, rfl⟩
  refine ⟨hsum, ?_, hpm, hpr, hmr, hPz, hMneg, hAC, hUnit⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨hp, hpj, hSAll E hSE, hEC⟩
  · exact ⟨hm, hmj, hSAll (F - E) (by rw [map_sub, hSF, hSE]), hmC⟩
  · exact ⟨hr, hrj, hSAll (1 - F) (by rw [map_sub, hSOne, hSF]), hrC⟩

/-- The trivial Frobenius-character case is the same weighted construction. -/
theorem oddCup_fixedFrobeniusCorners (η : G →* Rˣ) (s : G) (hηs : η s = 1)
    (j : R[G]) (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (n : ℕ) (hn : 0 < n) (w : R) (hs : s ^ n = 1) (hw : w * (n : R) = 1)
    (hZC : ∀ x : R[G], Commute (MonoidAlgebra.of R G (s ^ 2) * j) x) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let z := i (s ^ 2)
    let E := w • ∑ l ∈ Finset.range n, z ^ l
    let F := w • ∑ l ∈ Finset.range n, (z ^ 2) ^ l
    let jp := E * j
    let jm := (F - E) * j
    let jr := (1 - F) * j
    jp + jm + jr = j ∧
    (∀ k ∈ [jp, jm, jr], IsIdempotentElem k ∧ k * j = k ∧
      twistedGroupAlgebraStar η k = k ∧ ∀ x : R[G], Commute k x) ∧
    jp * jm = 0 ∧ jp * jr = 0 ∧ jm * jr = 0 ∧
    z * jp = jp ∧ z * jm = -jm ∧
    (∀ x : R[G], Commute ((z - i (s ^ 2)⁻¹) * jr) x) ∧
    IsUnit ((z - i (s ^ 2)⁻¹) * jr + (1 - jr)) := by
  have hZC' : ∀ x : R[G],
      Commute (MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R) * j) x := by
    simpa only [hηs, inv_one, Units.val_one, MonoidAlgebra.of_apply] using hZC
  simpa only [hηs, inv_one, Units.val_one, MonoidAlgebra.of_apply] using
    oddCup_fixedWeightedFrobeniusCorners η s j hj hC hSj n hn w hs hw hZC'

end JannsenWingberg
