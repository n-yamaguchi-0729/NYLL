/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupCenterCertificate
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedSkewTerms
public import Nyll.JannsenWingberg.Cohomology.OddCupTameNestedProjectors
public import Nyll.JannsenWingberg.Cohomology.OddCupTerminalCorner

/-! # The fixed inertia factor on which `t² = h` -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

/-- The inertia powers are self-adjoint on this factor, and averaging
over the inertia relation acts as the identity there. -/
private theorem inertiaSquareProjection
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hp : 2 < p) (η : G →* (ZMod p)ˣ) (t : G)
    (hSign : η t ^ ((p - 1) / 2) = -1)
    {n : ℕ} (hpn : ¬ p ∣ n) (j : (ZMod p)[G])
    (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hT : (MonoidAlgebra.of (ZMod p) G t) ^ 2 * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    let T := i t
    twistedGroupAlgebraStar η (T * j) = T * j ∧
      (∀ m : ℕ, δ (t ^ m) * j = 0) ∧
      (∀ m : ℕ, T ^ (2 * m) * j = (η t : R) ^ m • j) ∧
      T ^ p * j = -(T * j) ∧ E u * j = j := by
  intro R A i u θ E δ T
  let star := twistedGroupAlgebraStar η
  let h : R := η t
  let a₀ := (p - 1) / 2
  let Tj := T * j
  have hN : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have ha : 2 * a₀ = p - 1 := by
    have hod := Nat.two_mul_odd_div_two
      (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)))
    dsimp only [a₀]
    omega
  have hh : h ^ a₀ = -1 := congrArg Units.val hSign
  have hC' (x : A) : j * x = x * j := (hC x).eq
  have hProd (x y : A) : (x * j) * (y * j) = (x * y) * j := by
    rw [mul_assoc x, ← mul_assoc j y, hC' y, mul_assoc y, hj.eq, ← mul_assoc]
  have hProjStar (x : A) : star (x * j) = star x * j := by
    change twistedGroupAlgebraStar η (x * j) = _
    rw [twistedGroupAlgebraStar_mul, hSj, hC']
  have hBasisStar (g : G) : star (i g) = (η g : R) • i g⁻¹ := by
    change twistedGroupAlgebraStar η (MonoidAlgebra.single g 1) =
      (η g : R) • MonoidAlgebra.single g⁻¹ 1
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.smul_single', mul_one]
  have hBasisInv (g : G) : i g * i g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hBasisInv' (g : G) : i g⁻¹ * i g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hSelfT : star Tj = Tj := by
    change star (i t * j) = i t * j
    rw [hProjStar, hBasisStar, Algebra.smul_mul_assoc]
    calc
      h • (i t⁻¹ * j) = i t⁻¹ * (h • j) := by rw [Algebra.mul_smul_comm]
      _ = i t⁻¹ * (i t ^ 2 * j) := by rw [hT]
      _ = _ := by rw [pow_two, ← mul_assoc (i t⁻¹), ← mul_assoc (i t⁻¹), hBasisInv', one_mul]
  have hSelfTPow (m : ℕ) : star (i (t ^ m) * j) = i (t ^ m) * j := by
    induction m with
    | zero => rw [pow_zero, map_one, one_mul, hSj]
    | succ m ih =>
      have hl : i (t ^ (m + 1)) * j = (i t * j) * (i (t ^ m) * j) := by
        rw [hProd, ← map_mul, pow_succ']
      rw [hl]
      change twistedGroupAlgebraStar η ((i t * j) * (i (t ^ m) * j)) = _
      rw [twistedGroupAlgebraStar_mul, ih, hSelfT, hProd, hProd, ← map_mul, ← map_mul,
        ← pow_succ, ← pow_succ']
  have hδT (m : ℕ) : δ (t ^ m) * j = 0 := by
    change (i (t ^ m) - star (i (t ^ m))) * j = 0
    rw [sub_mul, ← hProjStar, hSelfTPow, sub_self]
  have hTpow (m : ℕ) : T ^ (2 * m) * j = h ^ m • j := by
    have hs : SemiconjBy j (T ^ 2) (algebraMap R A h) := by
      change j * T ^ 2 = algebraMap R A h * j
      rw [hC', ← Algebra.smul_def]
      exact hT
    rw [pow_mul, ← hC', (hs.pow_right m).eq, ← map_pow, ← Algebra.smul_def]
  have htP : T ^ p * j = -Tj := by
    have hExp : p = 2 * a₀ + 1 := by omega
    calc
      T ^ p * j = T ^ (2 * a₀ + 1) * j := congrArg (fun m => T ^ m * j) hExp
      _ = -Tj := by
        rw [pow_succ', mul_assoc, hTpow, hh, Algebra.mul_smul_comm, neg_one_smul]
  have hθu : θ u * j = j := by
    have hproj : (i u * j) * (i u * j) = (η u : R) • j := by
      have hUstar := hSelfTPow (p + 1)
      change star (i u * j) = i u * j at hUstar
      have hE : (i u * j) * star (i u * j) = (η u : R) • j := by
        rw [hProjStar, hBasisStar, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          hProd, hBasisInv, one_mul]
      rwa [hUstar] at hE
    have hTheta : θ u = (↑(η u)⁻¹ : R) • (i u * i u) := by
      rw [← map_mul, ← pow_two u]
      change MonoidAlgebra.single _ _ = _ • MonoidAlgebra.single _ 1
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hTheta, Algebra.smul_mul_assoc, ← hProd, hproj, smul_smul, Units.inv_mul, one_smul]
  have hEu : E u * j = j := by
    have hPow (m : ℕ) : θ u ^ m * j = j := by
      induction m with
      | zero => rw [pow_zero, one_mul]
      | succ m ih => rw [pow_succ', mul_assoc, ih, hθu]
    change (((n : R)⁻¹) • ∑ m ∈ Finset.range n, θ u ^ m) * j = j
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [hPow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hN, one_smul]
  exact ⟨hSelfT, hδT, hTpow, htP, hEu⟩

/-- On the inertia-square summand every Frobenius translate has central square
and anticommutes with projected inertia. -/
private theorem inertiaSquareFrobenius
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hp : 2 < p) (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f))
    (hSign : η t ^ ((p - 1) / 2) = -1)
    {n : ℕ} (hpn : ¬ p ∣ n) (hu : (t ^ (p + 1)) ^ n = 1) (j : (ZMod p)[G])
    (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hT : (MonoidAlgebra.of (ZMod p) G t) ^ 2 * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let Tj := i t * j
    (∀ (m : ℕ) (x : A), Commute (i (s * t ^ m) ^ 2 * j) x) ∧
      ∀ m : ℕ, Tj * (i (s * t ^ m) * j) + (i (s * t ^ m) * j) * Tj = 0 := by
  intro R A i Tj
  let u := t ^ (p + 1)
  let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
  let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
  let T := i t
  let S := i s
  let h : R := η t
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hN : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have hC' (x : A) : j * x = x * j := (hC x).eq
  have hProd (x y : A) : (x * j) * (y * j) = (x * y) * j := by
    rw [mul_assoc x, ← mul_assoc j y, hC' y, mul_assoc y, hj.eq, ← mul_assoc]
  have hProjPow (x : A) (m : ℕ) : x ^ m.succ * j = (x * j) ^ m.succ := by
    induction m with
    | zero => rw [pow_one, pow_one]
    | succ m ih =>
      calc
        x ^ (m.succ + 1) * j = (x * j) * (x * j) ^ m.succ := by
          rw [pow_succ' x m.succ, ← hProd, ih]
        _ = _ := (pow_succ' (x * j) m.succ).symm
  obtain ⟨_, _, hTpow, htP, hEu⟩ :=
    inertiaSquareProjection hp η t hSign hpn j hj hC hSj hT
  have hProjected : i (s * t * s⁻¹) * j = i (t ^ p) * j := by
    have supplied := oddCup_frobeniusPower_eq_prime_on_inertiaProjector η s t
      hpOdd f hf hConj n (n : R)⁻¹ hu hN 1
    change i (s * t ^ 1 * s⁻¹) * E u = i (t ^ (p * 1)) * E u at supplied
    simp only [pow_one, Nat.mul_one] at supplied
    calc
      i (s * t * s⁻¹) * j = (i (s * t * s⁻¹) * E u) * j := by
        rw [mul_assoc (i (s * t * s⁻¹)) (E u) j, hEu]
      _ = (i (t ^ p) * E u) * j := congrArg (· * j) supplied
      _ = i (t ^ p) * j := by rw [mul_assoc, hEu]
  have hSem : SemiconjBy S Tj (-Tj) := by
    have hRight : (i (s * t * s⁻¹) * j) * i s = i (s * t) * j := by
      rw [mul_assoc, hC' (i s), ← mul_assoc, ← map_mul,
        mul_assoc (s * t), inv_mul_cancel, mul_one]
    change S * (T * j) = (-Tj) * S
    calc
      S * (T * j) = i (s * t) * j := by rw [map_mul, mul_assoc]
      _ = (i (s * t * s⁻¹) * j) * S := hRight.symm
      _ = (T ^ p * j) * S := by rw [hProjected, map_pow]
      _ = _ := by rw [htP]
  have hZC : ∀ x : A, Commute ((S * S) * j) x := by
    have hNeg : SemiconjBy S (-Tj) Tj := by
      change S * (-Tj) = Tj * S
      rw [mul_neg, hSem.eq, neg_mul, neg_neg]
    have hComm : Commute (S * S) Tj := hNeg.mul_left hSem
    apply commute_of_generator_pair _ s t hGen
    · exact ((Commute.refl S).mul_left (Commute.refl S)).mul_left (hC S)
    · change ((S * S) * j) * T = T * ((S * S) * j)
      calc
        ((S * S) * j) * T = (S * S) * Tj := by rw [mul_assoc, hC']
        _ = Tj * (S * S) := hComm.eq
        _ = _ := by rw [mul_assoc, hC', ← mul_assoc]
  have hSPow (m : ℕ) : S * (T ^ m * j) = ((-1 : R) ^ m) • ((T ^ m * j) * S) := by
    cases m with
    | zero => simp only [pow_zero, one_mul, one_smul, hC' S]
    | succ m =>
      have hPow := (hSem.pow_right m.succ).eq
      change S * (T * j) ^ m.succ = (-(T * j)) ^ m.succ * S at hPow
      rw [← neg_one_smul R (T * j), smul_pow, Algebra.smul_mul_assoc, ← hProjPow] at hPow
      exact hPow
  have hSq (m : ℕ) : i (s * t ^ m) ^ 2 * j =
      (((-1 : R) ^ m) * h ^ m) • ((S * S) * j) := by
    calc
      i (s * t ^ m) ^ 2 * j = S * (T ^ m * (S * (T ^ m * j))) := by
        simp only [map_mul, map_pow, pow_two, mul_assoc, T, S]
      _ = ((-1 : R) ^ m) • (S * (T ^ m * ((T ^ m * j) * S))) := by
        rw [hSPow, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      _ = ((-1 : R) ^ m) • (S * ((T ^ (2 * m) * j) * S)) := by
        rw [← mul_assoc (T ^ m) (T ^ m * j) S, ← mul_assoc (T ^ m) (T ^ m) j,
          ← pow_add, two_mul]
      _ = _ := by
        rw [hTpow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hC' S, ← mul_assoc]
  have hSqC (m : ℕ) (x : A) : Commute (i (s * t ^ m) ^ 2 * j) x := by
    rw [hSq]
    change (_ • ((S * S) * j)) * x = x * (_ • ((S * S) * j))
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hZC x).eq]
  have hTj : Tj * j = Tj := by change (T * j) * j = _; rw [mul_assoc, hj.eq]
  have hAnti (m : ℕ) :
      Tj * (i (s * t ^ m) * j) + (i (s * t ^ m) * j) * Tj = 0 := by
    have hTP : Commute (T ^ m) Tj :=
      ((Commute.refl T).pow_left m).mul_right ((hC (T ^ m)).symm)
    have hU : SemiconjBy (i (s * t ^ m)) Tj (-Tj) := by
      rw [map_mul, map_pow]
      exact hSem.mul_left hTP
    let V := i (s * t ^ m)
    have hl : Tj * (V * j) = Tj * V := by rw [← hC' V, ← mul_assoc, hTj]
    have hr : (V * j) * Tj = V * Tj := by rw [mul_assoc, hC', hTj]
    rw [hl, hr, hU.eq, neg_mul, add_neg_cancel]
  exact ⟨hSqC, hAnti⟩

/-- On a fixed factor with inertia square equal to its character, the projected
inertia element is self-adjoint and anticommutes with the actual skew coefficient.
Their squares are central and give the required local hyperbolic projection. -/
theorem exists_twistedCupProjector_of_primePower_inertia_square
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite ((ZMod p)[G])] [IsSemisimpleRing ((ZMod p)[G])]
    (hp : 2 < p) (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f)) (a b : ℕ)
    (hSign : η t ^ ((p - 1) / 2) = -1)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ a) ^ n = 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) (j : (ZMod p)[G])
    (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hT : (MonoidAlgebra.of (ZMod p) G t) ^ 2 * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ b
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    let d := (c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)
    IsUnit d → twistedGroupAlgebraStar η d = -d →
      ∃ e : A, e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = j * d := by
  intro R A i u v z w θ E δ d hDUnit hDSkew
  let T := i t
  let star := twistedGroupAlgebraStar η
  let h : R := η t
  let Tj := T * j
  let dj := d * j
  let F := E v * j
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hN : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have hHalf : (2 : R)⁻¹ + (2 : R)⁻¹ = 1 := by
    have ht₂ : (2 : R) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
        ((CharP.cast_eq_zero_iff R p 2).mp hz))
    rw [← two_mul, mul_inv_cancel₀ ht₂]
  have hC' (x : A) : j * x = x * j := (hC x).eq
  have hProd (x y : A) : (x * j) * (y * j) = (x * y) * j := by
    rw [mul_assoc x, ← mul_assoc j y, hC' y, mul_assoc y, hj.eq, ← mul_assoc]
  have hProjStar (x : A) : star (x * j) = star x * j := by
    change twistedGroupAlgebraStar η (x * j) = _
    rw [twistedGroupAlgebraStar_mul, hSj, hC']
  obtain ⟨hSelfT, hδT, _, _, hEu⟩ :=
    inertiaSquareProjection hp η t hSign hpn j hj hC hSj hT
  change E u * j = j at hEu
  obtain ⟨hSqC, hAnti⟩ :=
    inertiaSquareFrobenius hp η s t hGen f hf hConj hSign hpn hu j hj hC hSj hT
  have hTj : Tj * j = Tj := by change (T * j) * j = _; rw [mul_assoc, hj.eq]
  have hδv := (twistedBasisDifference_inverse_off_projector η v n _ hv hN).2.1
  change δ v * E v = 0 at hδv
  obtain ⟨_, hC₁₂, _⟩ :=
    oddCup_nestedProjector_primePower_facts η s t hGen f hf hpOdd hConj a
      n hn hpn _ hN hu hv
  change ∀ x : A, (E v * E u) * x = x * (E v * E u) at hC₁₂
  have hFC (x : A) : Commute F x := by
    have he : F = (E v * E u) * j := by change E v * j = _; rw [mul_assoc, hEu]
    rw [he]
    have hce : Commute (E v * E u) x := hC₁₂ x
    exact hce.mul_left (hC x)
  have hF : F * F = F := by
    have hE : E v * E v = E v :=
      (twistedBasisDifference_inverse_off_projector η v n _ hv hN).1
    change (E v * j) * (E v * j) = _
    rw [hProd, hE]
  let av := δ v * j
  let aw := δ w * j
  have hVzero : av * F = 0 := by
    change (δ v * j) * (E v * j) = 0
    rw [hProd, hδv, zero_mul]
  have hZzero : (δ z : A) * j = 0 := hδT _
  have hUzero : (δ u : A) * j = 0 := hδT _
  have hD : dj = (c₂ : R) • av + (c₃ : R) • (aw * F) := by
    change ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) * j = _
    simp only [add_mul, Algebra.smul_mul_assoc, mul_assoc, hEu, hUzero, smul_zero, zero_add]
    change (c₂ : R) • av + ((c₃ : R) • (δ w * F) + (c₄ : R) • (δ z * F)) = _
    have hW : δ w * F = aw * F := by
      change δ w * (E v * j) = (δ w * j) * (E v * j)
      rw [hProd, mul_assoc]
    have hZ : δ z * F = 0 := by
      change δ z * (E v * j) = 0
      rw [← mul_assoc, ← hProd, hZzero, zero_mul]
    rw [hW, hZ, smul_zero, add_zero]
  have hV₂ := projectedSkewDifference_square_central η v j hj hC hSj (hSqC a)
  have hW₂ := projectedSkewDifference_square_central η w j hj hC hSj (hSqC b)
  have hvAnti := projectedSkewDifference_anticommutes η v j Tj hC hSj hSelfT (hAnti a)
  have hwAnti := projectedSkewDifference_anticommutes η w j Tj hC hSj hSelfT (hAnti b)
  change ∀ x : A, Commute (av * av) x at hV₂
  change ∀ x : A, Commute (aw * aw) x at hW₂
  change Tj * av + av * Tj = 0 at hvAnti
  change Tj * aw + aw * Tj = 0 at hwAnti
  have hvz : av * (aw * F) = 0 := by
    rw [← (hFC aw).eq, ← mul_assoc, hVzero, zero_mul]
  have hwz : (aw * F) * av = 0 := by
    rw [mul_assoc, (hFC av).eq, hVzero, mul_zero]
  have hWC (x : A) : Commute ((aw * F) * (aw * F)) x := by
    rw [mul_assoc aw, ← mul_assoc F, (hFC aw).eq, mul_assoc aw, hF, ← mul_assoc]
    exact (hW₂ x).mul_left (hFC x)
  have hDC (x : A) : Commute (dj * dj) x := by
    have he : dj * dj = ((c₂ : R) ^ 2) • (av * av) +
        ((c₃ : R) ^ 2) • ((aw * F) * (aw * F)) := by
      rw [hD]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hvz, hwz, smul_zero, add_zero, zero_add, smul_smul, pow_two (c₂ : R), pow_two (c₃ : R)]
    rw [he]
    apply Commute.add_left
    · change (_ • (av * av)) * x = x * (_ • (av * av))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hV₂ x).eq]
    · change (_ • ((aw * F) * (aw * F))) * x = x * (_ • ((aw * F) * (aw * F)))
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hWC x).eq]
  have hAntiD : Tj * dj + dj * Tj = 0 := by
    have hW : Tj * (aw * F) + (aw * F) * Tj = 0 := by
      rw [← mul_assoc Tj, mul_assoc aw, (hFC Tj).eq, ← mul_assoc aw, ← add_mul, hwAnti, zero_mul]
    rw [hD, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    calc
      _ = (c₂ : R) • (Tj * av + av * Tj) + (c₃ : R) • (Tj * (aw * F) + (aw * F) * Tj) := by
        simp only [smul_add]
        abel
      _ = _ := by rw [hvAnti, hW, smul_zero, smul_zero, zero_add]
  have hTC (x : A) : Commute (Tj * Tj) x := by
    change Commute ((T * j) * (T * j)) x
    rw [hProd, ← pow_two, hT]
    change (h • j) * x = x * (h • j)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hC']
  have hDj : dj * j = dj := by change (d * j) * j = _; rw [mul_assoc, hj.eq]
  have hDStar : star dj = -dj := by
    change star (d * j) = _
    rw [hProjStar, hDSkew, neg_mul]
  have hUPatch : IsUnit (Tj + (1 - j)) := by
    have he := isUnit_centralIdempotent_split j hj.eq hC' (i.toHomUnits t) 1
    change IsUnit (j * T + (1 - j) * 1) at he
    rwa [mul_one, hC' T] at he
  have hDPatch : IsUnit (dj + (1 - j)) := by
    obtain ⟨c, hc⟩ := hDUnit
    have he := isUnit_centralIdempotent_split j hj.eq hC' c 1
    change IsUnit (j * (c : A) + (1 - j) * 1) at he
    rwa [hc, mul_one, hC' d] at he
  obtain ⟨e, hej, he, hL⟩ := exists_twistedCupProjector_of_centerSquares_corner η j Tj dj
    (2 : R)⁻¹ hHalf hj hC hSj hTj hDj hSelfT hDStar hAntiD hTC hDC hUPatch hDPatch
  have hES : j * star e = star e := by
    have hStarE := congrArg star hej
    change twistedGroupAlgebraStar η (e * j) = star e at hStarE
    rwa [twistedGroupAlgebraStar_mul, hSj] at hStarE
  refine ⟨e, hej, he, ?_⟩
  change e * (d * j) + (d * j) * star e = d * j at hL
  have hLeft : e * (d * j) = e * d := by rw [← hC' d, ← mul_assoc e, hej]
  have hRight : (d * j) * star e = d * star e := by rw [mul_assoc, hES]
  rwa [hLeft, hRight, ← hC' d] at hL

/-- On a fixed factor with inertia square equal to its character, the projected
inertia element is self-adjoint and anticommutes with the actual skew coefficient.
Their squares are central and give the required local hyperbolic projection. -/
theorem exists_twistedCupProjector_of_inertia_square
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite ((ZMod p)[G])] [IsSemisimpleRing ((ZMod p)[G])]
    (hp : 2 < p) (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤) (hConj : s * t * s⁻¹ = t ^ p)
    (hSign : η t ^ ((p - 1) / 2) = -1)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ ((p - 1) / 2)) ^ n = 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) (j : (ZMod p)[G])
    (hj : IsIdempotentElem j) (hC : ∀ x : (ZMod p)[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j)
    (hT : (MonoidAlgebra.of (ZMod p) G t) ^ 2 * j = (η t : ZMod p) • j) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let w := s * z
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
    let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
    let d := (c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)
    IsUnit d → twistedGroupAlgebraStar η d = -d →
      ∃ e : A, e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = j * d := by
  intro R A i u v z w θ E δ d hDUnit hDSkew
  exact exists_twistedCupProjector_of_primePower_inertia_square hp η s t hGen 1
    (by decide) (by simpa only [pow_one] using hConj) ((p - 1) / 2) ((p + 1) / 2)
    hSign hn hpn hu hv c₁ c₂ c₃ c₄ j hj hC hSj hT hDUnit hDSkew

end JannsenWingberg
