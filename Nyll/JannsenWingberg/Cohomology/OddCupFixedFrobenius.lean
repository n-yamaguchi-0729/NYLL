/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Basic
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedFrobeniusProjection
import Nyll.JannsenWingberg.Cohomology.OddCupTameNestedProjectors
import Nyll.JannsenWingberg.Cohomology.OddCupTameTerminalSigns

/-! # The inertia-norm fixed branch of the odd cup coefficient over `ℚ_[p]` -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

private theorem oddCup_period_exponent {p : ℕ} (hp : 2 < p) :
    (p + 1) * (p - 1) + 1 = p * p := by
  have h : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have he : (p + 1) * (p - 1 + 1) = p * p + p := by rw [h, add_mul, one_mul]
  rw [mul_add, mul_one] at he
  omega

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Frobenius acts by the prime power on this corner. Its weighted square
is central and the half-inertia element is skew. -/
private theorem oddCup_fixedFrobeniusRelations (η : G →* (ZMod p)ˣ) (s t : G) (hp : 2 < p)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f)) (a : ℕ)
    (hSign : η t ^ ((p - 1) / 2) = -1)
    (n : ℕ) (hpn : ¬ p ∣ n) (hun : (t ^ (p + 1)) ^ n = 1)
    (j : (ZMod p)[G]) (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hU : (MonoidAlgebra.of (ZMod p) G t) ^ (p + 1) * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i : G →* A := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let y := t ^ ((p + 1) / 2)
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let z : A := MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
    E u * j = j ∧ (∀ x : A, Commute (z * j) x) ∧
      (i s * i y + i y * i s) * j = 0 ∧ (i v * i y + i y * i v) * j = 0 ∧
      (∀ m : ℕ, i (s * t ^ m) ^ 2 * j = (η (s * t ^ m) : R) • (z * j)) ∧
      i y ^ 2 * j = (η t : R) • j ∧ twistedGroupAlgebraStar η (i y) * j = -(i y * j) := by
  intro R A i u v y θ E z
  let a₀ := (p - 1) / 2
  let b₀ := (p + 1) / 2
  let z₀ := i (s ^ 2)
  let h : R := η t
  let S := twistedGroupAlgebraStar η
  let r := (n : R)⁻¹
  have hSignA : η t ^ a₀ = -1 := hSign
  have hN : r * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have hodd := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have ha : 2 * a₀ = p - 1 := by
    have h := Nat.two_mul_odd_div_two (Nat.odd_iff.mp hodd)
    dsimp only [a₀]
    omega
  have hb : b₀ = a₀ + 1 := by dsimp only [a₀, b₀]; omega
  have hbb : 2 * b₀ = p + 1 := by omega
  have hU₀ : i u * j = h • j := by change i (t ^ (p + 1)) * j = _; rwa [map_pow]
  have hPow (x : A) (c : R) (hx : x * j = c • j) (m : ℕ) : x ^ m * j = c ^ m • j := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, one_smul]
    | succ m ih => rw [pow_succ' x, mul_assoc, ih, Algebra.mul_smul_comm, hx, smul_smul, pow_succ]
  have hUrank : h ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (Units.ne_zero (η t))
  have hHsign : h ^ a₀ = -1 := by
    have hz := congrArg Units.val hSign
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hz
  have hUneg : i u ^ a₀ * j = -j := by rw [hPow _ h hU₀, hHsign, neg_one_smul]
  have hCorner (x x' : A) : (x * j) * (x' * j) = (x * x') * j := by
    rw [mul_assoc x, ← mul_assoc j, (hC x').eq, mul_assoc x', hj.eq, ← mul_assoc]
  have hθdef (g : G) : θ g = (↑(η g)⁻¹ : R) • i g ^ 2 := by
    rw [← map_pow]
    change MonoidAlgebra.single _ _ = _ • MonoidAlgebra.single _ 1
    rw [MonoidAlgebra.smul_single', mul_one]
  have hηU : (η u : R) = h ^ 2 := by
    change (η (t ^ (p + 1)) : R) = _
    rw [map_pow, Units.val_pow_eq_pow_val, show p + 1 = (p - 1) + 2 by omega,
      pow_add, hUrank, one_mul]
  have hθu : θ u * j = j := by
    rw [hθdef, Algebra.smul_mul_assoc, hPow _ h hU₀, smul_smul, ← hηU, Units.inv_mul, one_smul]
  have hEu : E u * j = j := by
    change (r • ∑ l ∈ Finset.range n, θ u ^ l) * j = j
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [hPow _ 1 ((hθu).trans (one_smul _ _).symm), one_pow, one_smul, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul R, smul_smul, hN]
  have hProjected (m : ℕ) :
      i (s * t ^ m * s⁻¹) * j = i (t ^ (p * m)) * j := by
    have supplied := oddCup_frobeniusPower_eq_prime_on_inertiaProjector η s t
      hodd f hf hConj n r hun hN m
    change i (s * t ^ m * s⁻¹) * E u = i (t ^ (p * m)) * E u at supplied
    calc
      i (s * t ^ m * s⁻¹) * j = (i (s * t ^ m * s⁻¹) * E u) * j := by
        rw [mul_assoc (i (s * t ^ m * s⁻¹)) (E u) j, hEu]
      _ = (i (t ^ (p * m)) * E u) * j := congrArg (· * j) supplied
      _ = i (t ^ (p * m)) * j := by rw [mul_assoc (i (t ^ (p * m))) (E u) j, hEu]
  have hTperiod : i (t ^ (p * p)) * j = i t * j := by
    rw [← oddCup_period_exponent hp, pow_succ', pow_mul, map_mul, map_pow i u, mul_assoc,
      hPow _ h hU₀, hUrank, one_smul]
  have hConjCorner (g : G) :
      i s * (i g * j) * i s⁻¹ = i (s * g * s⁻¹) * j := by
    rw [map_mul, map_mul]
    simp only [mul_assoc]
    rw [(hC (i s⁻¹)).eq]
  have hConj₂ : i (s ^ 2 * t * (s ^ 2)⁻¹) * j = i t * j := by
    have hP₁ : i (s * t * s⁻¹) * j = i (t ^ p) * j := by
      simpa only [pow_one, Nat.mul_one] using hProjected 1
    calc
      i (s ^ 2 * t * (s ^ 2)⁻¹) * j =
          i s * (i (s * t * s⁻¹) * j) * i s⁻¹ := by
        rw [hConjCorner]
        exact congrArg (fun g : G => i g * j) (by simp only [pow_two]; group)
      _ = i s * (i (t ^ p) * j) * i s⁻¹ := by rw [hP₁]
      _ = i (s * t ^ p * s⁻¹) * j := hConjCorner (t ^ p)
      _ = i (t ^ (p * p)) * j := hProjected p
      _ = i t * j := hTperiod
  have hConjMove (g x : G) :
      (i (g * x * g⁻¹) * j) * i g = i g * i x * j := by
    rw [map_mul, map_mul, mul_assoc (i g * i x * i g⁻¹), (hC (i g)).eq,
      ← mul_assoc (i g * i x * i g⁻¹), mul_assoc (i g * i x),
      ← map_mul i g⁻¹ g, inv_mul_cancel, map_one, mul_one]
  have hZt : Commute (z₀ * j) (i t) := by
    have hr := congrArg (· * z₀) hConj₂
    change (i (s ^ 2 * t * (s ^ 2)⁻¹) * j) * i (s ^ 2) = (i t * j) * z₀ at hr
    rw [hConjMove (s ^ 2) t] at hr
    rw [mul_assoc (i t), (hC z₀).eq, ← mul_assoc (i t)] at hr
    change (z₀ * j) * i t = i t * (z₀ * j)
    rw [mul_assoc z₀, (hC (i t)).eq, ← mul_assoc z₀, ← mul_assoc (i t)]
    exact hr
  have hZs : Commute (z₀ * j) (i s) :=
    (((Commute.refl s).pow_left 2).map i).mul_left (hC (i s))
  have hZ₀C (x : A) : Commute (z₀ * j) x :=
    commute_of_generator_pair (z₀ * j) s t hGen hZs hZt x
  have hZdef : z = (↑(η s)⁻¹ : R) • z₀ := by
    change MonoidAlgebra.single (s ^ 2) _ = _ • MonoidAlgebra.single (s ^ 2) 1
    rw [MonoidAlgebra.smul_single', mul_one]
  have hZC (x : A) : Commute (z * j) x := by
    change (z * j) * x = x * (z * j)
    rw [hZdef, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, (hZ₀C x).eq]
  have hYpow : p * b₀ = b₀ + (p + 1) * a₀ := by
    have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    calc
      p * b₀ = (p - 1 + 1) * b₀ := congrArg (· * b₀) hp₁.symm
      _ = (p - 1) * b₀ + b₀ := by rw [add_mul, one_mul]
      _ = _ := by rw [← ha, ← hbb]; ring
  have hYconj : i (s * y * s⁻¹) * j = -(i y * j) := by
    change i (s * t ^ b₀ * s⁻¹) * j = -(i (t ^ b₀) * j)
    rw [hProjected, hYpow, pow_add, pow_mul, map_mul, map_pow i u, mul_assoc, hUneg, mul_neg]
  have hSY : (i s * i y + i y * i s) * j = 0 := by
    have hs := congrArg (· * i s) hYconj
    rw [hConjMove, neg_mul, mul_assoc (i y), (hC (i s)).eq, ← mul_assoc (i y)] at hs
    rw [add_mul, hs, neg_add_cancel]
  have hYt : Commute (i (t ^ a)) (i y) :=
    (((Commute.refl t).pow_pow a b₀).map i)
  have hVY : (i v * i y + i y * i v) * j = 0 := by
    change (i (s * t ^ a) * i y + i y * i (s * t ^ a)) * j = 0
    rw [map_mul, mul_assoc (i s) (i (t ^ a)), hYt.eq, ← mul_assoc (i s), ← mul_assoc (i y),
      ← add_mul, mul_assoc, ← (hC (i (t ^ a))).eq, ← mul_assoc, hSY, zero_mul]
  have hSquare (m : ℕ) : i (s * t ^ m) ^ 2 * j = h ^ m • (z₀ * j) := by
    have hGroup : (s * t ^ m) ^ 2 = (s * t ^ m * s⁻¹) * s ^ 2 * t ^ m := by
      simp only [pow_two]
      group
    have he : p * m + m = (p + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    have hzFix : (z₀ * j) * j = z₀ * j := by rw [mul_assoc, hj.eq]
    calc
      i (s * t ^ m) ^ 2 * j =
          ((i (s * t ^ m * s⁻¹) * j) * (z₀ * j)) * (i (t ^ m) * j) := by
        rw [hCorner, hCorner]
        change i (s * t ^ m) ^ 2 * j = (i (s * t ^ m * s⁻¹) * i (s ^ 2) * i (t ^ m)) * j
        rw [← map_mul, ← map_mul, ← map_pow, hGroup]
      _ = (z₀ * j) * ((i (t ^ (p * m)) * j) * (i (t ^ m) * j)) := by
        rw [hProjected, ← (hZ₀C (i (t ^ (p * m)) * j)).eq, mul_assoc]
      _ = (z₀ * j) * (i u ^ m * j) := by
        rw [hCorner, ← map_mul, ← pow_add, he, pow_mul, map_pow]
      _ = h ^ m • (z₀ * j) := by
        rw [hPow _ h hU₀, Algebra.mul_smul_comm, hzFix]
  have hSquareη (m : ℕ) : i (s * t ^ m) ^ 2 * j =
      (η (s * t ^ m) : R) • (z * j) := by
    rw [hSquare, hZdef, Algebra.smul_mul_assoc, smul_smul,
      map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    change h ^ m • (z₀ * j) =
      (((η s : R) * h ^ m) * (↑(η s)⁻¹ : R)) • (z₀ * j)
    rw [mul_comm (η s : R) (h ^ m), mul_assoc, Units.mul_inv, mul_one]
  have hY₂ : i y ^ 2 * j = h • j := by
    change i (t ^ b₀) ^ 2 * j = _
    rw [← map_pow, ← pow_mul, Nat.mul_comm b₀, hbb]
    exact hU₀
  have hηy : (η y : R) = -h := by
    have hy : η y = -(η t) := by
      change η (t ^ b₀) = _
      rw [hb, map_pow, pow_succ, hSignA, neg_one_mul]
    exact congrArg Units.val hy
  have hYS : S (i y) * j = -(i y * j) := by
    have hcoef : (-1 : R) * h = (η y : R) := by rw [hηy, neg_one_mul]
    simpa only [neg_one_smul] using twistedBasisStar_mul_of_cornerSquare η y j h (-1) hY₂ hcoef
  exact ⟨hEu, hZC, hSY, hVY, hSquareη, hY₂, hYS⟩

/-- The weighted sparse cup coefficient admits a projection on every fixed central factor where
the `(p + 1)`-st inertia power equals its cyclotomic scalar, with arbitrary
Frobenius character and inertia exponents. -/
theorem exists_oddCup_primePower_fixedFrobeniusProjection [Finite (ZMod p)[G]]
    [IsSemisimpleRing (ZMod p)[G]] (η : G →* (ZMod p)ˣ) (s t : G) (hp : 2 < p)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f)) (a b : ℕ)
    (hSign : η t ^ ((p - 1) / 2) = -1)
    (rV : (ZMod p)ˣ) (hrV : (rV : ZMod p) ^ 2 = -(η (s * t ^ a) : ZMod p))
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (hsn : s ^ n = 1)
    (hun : (t ^ (p + 1)) ^ n = 1) (_hvn : (s * t ^ a) ^ n = 1)
    (j : (ZMod p)[G]) (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hU : (MonoidAlgebra.of (ZMod p) G t) ^ (p + 1) * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i : G →* A := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let y := t ^ ((p + 1) / 2)
    let w := s * t ^ b
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    let d := (↑(η u)⁻¹ : R) • δ u + (↑(η v)⁻¹ : R) • (δ v * E u) +
      ((↑(η w)⁻¹ : R) • δ w + (↑(η y)⁻¹ : R) • δ y) * (E v * E u)
    IsUnit d →
      ∃ e : A, e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = j * d := by
  intro R A i u v y w θ E δ d hdU
  let z : A := MonoidAlgebra.single (s ^ 2) (↑(η s)⁻¹ : R)
  let h : R := η t
  let S := twistedGroupAlgebraStar η
  let r := (n : R)⁻¹
  let half := (2 : R)⁻¹
  have hN : r * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have htwo : (2 : R) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff R p 2).mp hz))
  have hh : half + half = 1 := by
    change (2 : R)⁻¹ + (2 : R)⁻¹ = 1
    rw [← two_mul, mul_inv_cancel₀ htwo]
  obtain ⟨hEu, hZC, hSY, hVY, hSquareη, hY₂, hYS⟩ :=
    oddCup_fixedFrobeniusRelations η s t hp hGen f hf hConj a hSign n hpn hun j hj hC hU
  change E u * j = j at hEu
  change S (i y) * j = -(i y * j) at hYS
  have hCorner (x x' : A) : (x * j) * (x' * j) = (x * x') * j := by
    rw [mul_assoc x, ← mul_assoc j, (hC x').eq, mul_assoc x', hj.eq, ← mul_assoc]
  have hθdef (g : G) : θ g = (↑(η g)⁻¹ : R) • i g ^ 2 := by
    rw [← map_pow]
    change MonoidAlgebra.single _ _ = _ • MonoidAlgebra.single _ 1
    rw [MonoidAlgebra.smul_single', mul_one]
  have hV₂ : i v ^ 2 * j = (η v : R) • (z * j) := hSquareη a
  have hW₂ : i w ^ 2 * j = (η w : R) • (z * j) := hSquareη b
  have hθv : θ v * j = z * j := by
    rw [hθdef, Algebra.smul_mul_assoc, hV₂, smul_smul, Units.inv_mul, one_smul]
  let E₀ : A := r • ∑ l ∈ Finset.range n, z ^ l
  let jp := E₀ * j
  have hEv : E v * j = jp := by
    have heq (l : ℕ) : θ v ^ l * j = z ^ l * j := by
      induction l with
      | zero => rw [pow_zero, pow_zero]
      | succ l ih => rw [pow_succ, pow_succ, ← hCorner, ← hCorner, ih, hθv]
    change (r • ∑ l ∈ Finset.range n, θ v ^ l) * j = E₀ * j
    change _ = (r • ∑ l ∈ Finset.range n, z ^ l) * j
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
    exact congrArg (r • ·) (Finset.sum_congr rfl (fun l _ => heq l))
  let e := E v * E u
  have heJ : e * j = jp := by change (E v * E u) * j = _; rw [mul_assoc, hEu, hEv]
  have hJp : j * jp = jp := by
    change j * (E₀ * j) = E₀ * j
    rw [← mul_assoc, (hC E₀).eq, mul_assoc, hj.eq]
  have hZjp : z * jp = jp :=
    (oddCup_fixedWeightedFrobeniusCorners η s j hj hC hSj n hn r hsn hN hZC).2.2.2.2.2.1
  have hWjp : i w ^ 2 * jp = (η w : R) • jp := by
    calc
      i w ^ 2 * jp = (i w ^ 2 * j) * jp := by rw [mul_assoc, hJp]
      _ = (η w : R) • (z * jp) := by
        rw [hW₂, Algebra.smul_mul_assoc, mul_assoc, hJp]
      _ = (η w : R) • jp := by rw [hZjp]
  have hWp : S (i w) * jp = i w * jp := by
    simpa only [one_smul] using
      twistedBasisStar_mul_of_cornerSquare η w jp (η w : R) 1 hWjp (by rw [one_mul])
  have hYp : S (i y) * jp = -(i y * jp) := by
    calc
      S (i y) * jp = (S (i y) * j) * jp := by rw [mul_assoc, hJp]
      _ = -(i y * j) * jp := by rw [hYS]
      _ = -(i y * jp) := by rw [neg_mul, mul_assoc, hJp]
  have hδu : δ u * j = 0 := by
    have hu0 := (twistedBasisDifference_inverse_off_projector η u n r hun hN).2.1
    change δ u * E u = 0 at hu0
    calc δ u * j = (δ u * E u) * j := by rw [mul_assoc, hEu]
         _ = 0 := by rw [hu0, zero_mul]
  let c₂ : R := ↑(η v)⁻¹
  let c₄ : R := ↑(η y)⁻¹
  have hd : d * j = c₂ • (δ v * j) + (2 * c₄) • (i y * jp) := by
    change ((↑(η u)⁻¹ : R) • δ u + c₂ • (δ v * E u) +
      ((↑(η w)⁻¹ : R) • δ w + c₄ • δ y) * e) * j = _
    simp only [add_mul, Algebra.smul_mul_assoc, hδu, smul_zero, zero_add, mul_assoc _ _ j,
      hEu, heJ]
    rw [show δ w * jp = 0 by change (i w - S (i w)) * jp = 0; rw [sub_mul, hWp, sub_self],
      show δ y * jp = (i y * jp) + (i y * jp) by
        change (i y - S (i y)) * jp = _
        rw [sub_mul, hYp, sub_neg_eq_add],
      smul_zero, zero_add, smul_add, two_mul, add_smul]
  obtain ⟨e₀, he₀j, he₀, hScore⟩ := exists_twistedCupProjector_of_weightedFrobeniusCorners η s v y
    rV hrV j hj hC hSj n hn r half hsn hN hh hZC h c₂ c₄ d hdU hV₂ hY₂ hYS hSY hVY hd
  exact ⟨e₀, he₀j, he₀, hScore.trans (hC d).eq.symm⟩

/-- The weighted sparse cup coefficient admits a projection on every fixed central factor where
the `(p + 1)`-st inertia power equals its cyclotomic scalar and Frobenius has character one. -/
theorem exists_oddCup_fixedFrobeniusProjection [Finite (ZMod p)[G]]
    [IsSemisimpleRing (ZMod p)[G]] (η : G →* (ZMod p)ˣ) (s t : G) (hp : 2 < p)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤) (hConj : s * t * s⁻¹ = t ^ p)
    (hSign : η t ^ ((p - 1) / 2) = -1) (hηs : η s = 1)
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (hsn : s ^ n = 1)
    (hun : (t ^ (p + 1)) ^ n = 1) (hvn : (s * t ^ ((p - 1) / 2)) ^ n = 1)
    (j : (ZMod p)[G]) (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hU : (MonoidAlgebra.of (ZMod p) G t) ^ (p + 1) * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i : G →* A := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let y := t ^ ((p + 1) / 2)
    let w := s * y
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    let d := (↑(η u)⁻¹ : R) • δ u + (↑(η v)⁻¹ : R) • (δ v * E u) +
      ((↑(η w)⁻¹ : R) • δ w + (↑(η y)⁻¹ : R) • δ y) * (E v * E u)
    IsUnit d →
      ∃ e : A, e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = j * d := by
  intro R A i u v y w θ E δ d hdU
  have hηv : η (s * t ^ ((p - 1) / 2)) = -1 := by
    rw [map_mul, hηs, map_pow, hSign, one_mul]
  have hRoot : ((1 : (ZMod p)ˣ) : ZMod p) ^ 2 = -(η (s * t ^ ((p - 1) / 2)) : ZMod p) := by
    rw [hηv, Units.val_neg, Units.val_one, neg_neg, one_pow]
  exact exists_oddCup_primePower_fixedFrobeniusProjection η s t hp hGen 1
    (by decide) (by simpa only [pow_one] using hConj) ((p - 1) / 2) ((p + 1) / 2)
    hSign 1 hRoot n hn hpn hsn hun hvn j hj hC hSj hU hdU

end JannsenWingberg
