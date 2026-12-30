/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupSparseUnit
public import Nyll.JannsenWingberg.Cohomology.OddCupTameNestedProjectors
public import Nyll.JannsenWingberg.Cohomology.OddCupTameTerminalSigns
public import Nyll.JannsenWingberg.Cohomology.OddCupTerminalCorner

/-! # Invertibility of the sparse coefficient in the dyadic tame group ring -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- The four ordered skew terms of the odd auxiliary word form a unit in the
dyadic group ring. The last corner is the sum of units supported on the two
eigenspaces of the inertia involution. -/
theorem isUnit_oddCup_primePower_tameSparseCoefficient (η : G →* (ZMod p)ˣ) (s t : G)
    (hp : 2 < p) (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f))
    (hSign : (η t) ^ ((p - 1) / 2) = -1) (a k : ℕ)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ a) ^ n = 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) :
    let R := ZMod p
    let A := R[G]
    let i : G →* A := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let w := s * t ^ (a + (2 * k + 1))
    let z := t ^ ((p + 1) / 2)
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ g ^ j
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    IsUnit ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) := by
  intro R A i u v w z θ E δ
  let a₀ := (p - 1) / 2
  let e := E v * E u
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have ha₀ : 2 * a₀ = p - 1 := by
    have hod := Nat.two_mul_odd_div_two (Nat.odd_iff.mp hpOdd)
    dsimp only [a₀]
    omega
  have hb : (p + 1) / 2 = a₀ + 1 := by dsimp only [a₀]; omega
  have hab : 2 * (a₀ + 1) = p + 1 := by omega
  have hnorm : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  obtain ⟨hC₁, hCe, hCu, hu₂, hShift⟩ :=
    oddCup_nestedProjector_primePower_facts η s t hGen f hf hpOdd hConj a
      n hn hpn _ hnorm hu hv
  change ∀ x : A, e * x = x * e at hCe
  change ∀ x : A, i u * e * x = x * (i u * e) at hCu
  change i u ^ 2 * e = ((η t : R) ^ 2) • e at hu₂
  let c : R := (η v : R) * (η t : R) ^ (2 * k)
  have hPower (m : ℕ) : (i u ^ 2) ^ m * e = ((η t : R) ^ 2) ^ m • e := by
    induction m with
    | zero => rw [pow_zero, one_mul, pow_zero, one_smul]
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, hu₂, smul_smul,
        pow_succ ((η t : R) ^ 2) m]
  have hOddPower : i u ^ (2 * k + 1) * e = (η t : R) ^ (2 * k) • (i u * e) := by
    rw [pow_succ' (i u) (2 * k), mul_assoc, pow_mul (i u) 2 k, hPower,
      Algebra.mul_smul_comm, ← pow_mul]
  have hW₂ : i w ^ 2 * e = c • (i u * e) := by
    change i (s * t ^ (a + (2 * k + 1))) ^ 2 * e = _
    rw [hShift, hOddPower, smul_smul]
  have hZ₂ : i z ^ 2 * e = i u * e := by
    rw [← map_pow]
    change i ((t ^ ((p + 1) / 2)) ^ 2) * e = i (t ^ (p + 1)) * e
    rw [← pow_mul, hb, Nat.mul_comm (a₀ + 1) 2, hab]
  have hηW : (η w : R) = c * (η t : R) := by
    change (η (s * t ^ (a + (2 * k + 1))) : R) =
      ((η (s * t ^ a) : R) * (η t : R) ^ (2 * k)) * (η t : R)
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      pow_add, pow_one, mul_assoc]
  have hηZ : (η z : R) = -(η t : R) := by
    have hz : η z = -(η t) := by
      change η (t ^ ((p + 1) / 2)) = _
      rw [hb, map_pow, pow_succ, hSign, neg_one_mul]
    exact congrArg Units.val hz
  let d₀ : A := (↑(η t)⁻¹ : R) • i u
  obtain ⟨hD₀, hSW, hSZ⟩ := oddCup_terminalSign_identities_of_squares η u w z
    (η t) c e hCe hηW hηZ hu₂ hW₂ hZ₂
  change d₀ ^ 2 * e = e at hD₀
  change twistedGroupAlgebraStar η (i w) * e = d₀ * i w * e at hSW
  change twistedGroupAlgebraStar η (i z) * e = -(d₀ * i z * e) at hSZ
  have he₁ : E u * E u = E u :=
    (twistedBasisDifference_inverse_off_projector η u n _ hu hnorm).1
  have he₂ : E v * E v = E v :=
    (twistedBasisDifference_inverse_off_projector η v n _ hv hnorm).1
  have he : e * e = e := by
    change (E v * E u) * (E v * E u) = E v * E u
    rw [mul_assoc (E v), ← mul_assoc (E u), hC₁ (E v), mul_assoc (E v),
      he₁, ← mul_assoc, he₂]
  let c := 1 - e
  let d := d₀ * e + c
  have hec : e * c = 0 := by change e * (1 - e) = 0; rw [mul_sub, mul_one, he, sub_self]
  have hce : c * e = 0 := by change (1 - e) * e = 0; rw [sub_mul, one_mul, he, sub_self]
  have hcc : c * c = c := by change c * (1 - e) = c; rw [mul_sub, mul_one, hce, sub_zero]
  have hds : d * e = d₀ * e := by
    change (d₀ * e + c) * e = _
    rw [add_mul, hce, add_zero, mul_assoc, he]
  have hdSq : d * d = 1 := by
    have hx : (d₀ * e) * c = 0 := by rw [mul_assoc, hec, mul_zero]
    have hy : c * (d₀ * e) = 0 := by
      change (1 - e) * (d₀ * e) = 0
      have hproj : e * (d₀ * e) = d₀ * e := by
        rw [← mul_assoc e d₀ e, hCe d₀, mul_assoc d₀ e e, he]
      rw [sub_mul, one_mul, hproj, sub_self]
    have hxx : (d₀ * e) * (d₀ * e) = e := by
      rw [mul_assoc d₀, ← mul_assoc e, hCe d₀, mul_assoc d₀, he,
        ← mul_assoc d₀, ← pow_two, hD₀]
    change (d₀ * e + c) * (d₀ * e + c) = 1
    rw [mul_add, add_mul, add_mul, hxx, hx, hy, hcc, add_zero, zero_add]
    exact add_sub_cancel e 1
  have hCd (x : A) : d * x = x * d := by
    have hde : (d₀ * e) * x = x * (d₀ * e) := by
      change (((↑(η t)⁻¹ : R) • i u) * e) * x = x * (((↑(η t)⁻¹ : R) • i u) * e)
      rw [Algebra.smul_mul_assoc (↑(η t)⁻¹ : R) (i u) e]
      exact ((Algebra.smul_mul_assoc (↑(η t)⁻¹ : R) (i u * e) x).trans
        (congrArg ((↑(η t)⁻¹ : R) • ·) (hCu x))).trans
          (Algebra.mul_smul_comm (↑(η t)⁻¹ : R) x (i u * e)).symm
    change (d₀ * e + (1 - e)) * x = x * (d₀ * e + (1 - e))
    rw [add_mul, mul_add, hde, sub_mul, mul_sub, one_mul, mul_one, hCe x]
  have hMove (x : A) : d * x * e = d₀ * x * e := by
    calc
      d * x * e = (d * e) * x := by rw [mul_assoc, ← hCe x, ← mul_assoc]
      _ = _ := by rw [hds, mul_assoc, hCe x, ← mul_assoc]
  let aW := Units.map (algebraMap R A).toMonoidHom c₃ * i.toHomUnits w
  let aZ := Units.map (algebraMap R A).toMonoidHom c₄ * i.toHomUnits z
  have haW : (aW : A) = (c₃ : R) • i w := (Algebra.smul_def _ _).symm
  have haZ : (aZ : A) = (c₄ : R) • i z := (Algebra.smul_def _ _).symm
  let half : R := (2 : R)⁻¹
  have htwo : (2 : R) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff R p 2).mp hz))
  have hh : half + half = 1 := by rw [← two_mul, mul_inv_cancel₀ htwo]
  let f := (1 - d) * (aW : A) + (1 + d) * (aZ : A)
  have hf : IsUnit f := isUnit_terminal_sign_split d hdSq hCd half hh aW aZ
  have hfe : f * e = ((c₃ : R) • δ w + (c₄ : R) • δ z) * e := by
    have hWe : ((1 - d) * (aW : A)) * e = (c₃ : R) • (δ w * e) := by
      rw [haW, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      apply congrArg ((c₃ : R) • ·)
      change ((1 - d) * i w) * e =
        (i w - twistedGroupAlgebraStar η (i w)) * e
      rw [sub_mul, one_mul, sub_mul, sub_mul, hMove, hSW]
    have hZe : ((1 + d) * (aZ : A)) * e = (c₄ : R) • (δ z * e) := by
      rw [haZ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      apply congrArg ((c₄ : R) • ·)
      change ((1 + d) * i z) * e =
        (i z - twistedGroupAlgebraStar η (i z)) * e
      rw [add_mul, one_mul, add_mul, sub_mul, hMove, hSZ, sub_neg_eq_add]
    change ((1 - d) * (aW : A) + (1 + d) * (aZ : A)) * e = _
    rw [add_mul, hWe, hZe, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  apply isUnit_sparse_skew_of_terminal_corner η u v n _ hu hv hnorm c₁ c₂
    ((c₃ : R) • δ w + (c₄ : R) • δ z) hC₁ hCe
  change IsUnit (((c₃ : R) • δ w + (c₄ : R) • δ z) * e + c)
  obtain ⟨q, hq⟩ := hf
  have h := isUnit_centralIdempotent_split e he hCe q 1
  change IsUnit (e * (q : A) + c * 1) at h
  rwa [hq, mul_one, hCe f, hfe] at h

/-- The original adjacent-exponent unit is the same arbitrary-degree construction. -/
theorem isUnit_oddCup_tameSparseCoefficient (η : G →* (ZMod p)ˣ) (s t : G)
    (hp : 2 < p) (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (hConj : s * t * s⁻¹ = t ^ p) (hSign : (η t) ^ ((p - 1) / 2) = -1)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ ((p - 1) / 2)) ^ n = 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) :
    let R := ZMod p
    let A := R[G]
    let i : G →* A := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let w := s * t ^ ((p + 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ g ^ j
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    IsUnit ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) := by
  intro R A i u v w z θ E δ
  have hb : (p - 1) / 2 + (2 * 0 + 1) = (p + 1) / 2 := by omega
  have supplied := isUnit_oddCup_primePower_tameSparseCoefficient η s t hp hGen 1
    (by decide) (by simpa only [pow_one] using hConj) hSign ((p - 1) / 2) 0
    hn hpn hu hv c₁ c₂ c₃ c₄
  simpa only [hb] using supplied

end JannsenWingberg
