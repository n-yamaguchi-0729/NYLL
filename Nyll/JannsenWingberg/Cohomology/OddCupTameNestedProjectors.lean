/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTameCentrality

/-! # The nested central projectors of the odd tame cup coefficient -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

/-- A group-algebra element commuting with a generating pair commutes with
every group-algebra element. -/
theorem commute_of_generator_pair {R G : Type*} [CommRing R] [Group G]
    (x : R[G]) (s t : G) (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (hs : Commute x (MonoidAlgebra.of R G s)) (ht : Commute x (MonoidAlgebra.of R G t)) :
    ∀ y : R[G], x * y = y * x := by
  let i : G →* R[G] := MonoidAlgebra.of R G
  have hg (g : G) : Commute x (i g) := by
    have h : g ∈ Subgroup.closure ({s, t} : Set G) := by rw [hGen]; trivial
    induction h using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hs
      · exact ht
    | one => rw [map_one]; exact Commute.one_right x
    | mul g u _ _ hg hu => rw [map_mul]; exact hg.mul_right hu
    | inv g _ hg =>
      change Commute x (↑(i.toHomUnits g⁻¹) : R[G])
      rw [map_inv]
      exact hg.units_inv_right
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, zero_mul]
  | add z w hz hw => rw [mul_add, add_mul, hz, hw]
  | single g r =>
    have h : MonoidAlgebra.single g r = r • i g := by
      change MonoidAlgebra.single g r = r • MonoidAlgebra.single g 1
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [h, Algebra.mul_smul_comm]
    calc
      r • (x * i g) = r • (i g * x) := congrArg (r • ·) (hg g).eq
      _ = (r • i g) * x := (Algebra.smul_mul_assoc r (i g) x).symm

private theorem square_mul_twistedProjector {R G : Type*} [CommRing R] [Group G]
    (η : G →* Rˣ) (g : G) (n : ℕ) (w : R) (hg : g ^ n = 1) (hw : w * (n : R) = 1) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let θ := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    i g ^ 2 * E = (η g : R) • E := by
  intro i θ E
  have h := (twistedBasisDifference_inverse_off_projector η g n w hg hw).2.1
  change (i g - twistedGroupAlgebraStar η (i g)) * E = 0 at h
  rw [sub_mul, sub_eq_zero] at h
  have hProduct : i g * twistedGroupAlgebraStar η (i g) = (η g : R) • (1 : R[G]) := by
    change MonoidAlgebra.single g 1 * twistedGroupAlgebraStar η (MonoidAlgebra.single g 1) = _
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.single_mul_single,
      mul_inv_cancel, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  calc
    i g ^ 2 * E = i g * (i g * E) := by rw [pow_two, mul_assoc]
    _ = (i g * twistedGroupAlgebraStar η (i g)) * E := by rw [h, mul_assoc]
    _ = _ := by rw [hProduct, Algebra.smul_mul_assoc, one_mul]

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private theorem pow_mul_eq_of_modEq_fixed {A : Type*} [Monoid A]
    (x y : A) (N : ℕ) (hN : x ^ N * y = y) (a b : ℕ) (hab : Nat.ModEq N a b) :
    x ^ a * y = x ^ b * y := by
  have hPow (k : ℕ) : (x ^ N) ^ k * y = y := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, ih, hN]
  have hReduce (k : ℕ) : x ^ k * y = x ^ (k % N) * y := by
    calc
      x ^ k * y = x ^ (k % N + N * (k / N)) * y := by
        rw [Nat.mod_add_div]
      _ = x ^ (k % N) * y := by rw [pow_add, pow_mul, mul_assoc, hPow]
  rw [hReduce a, hReduce b, show a % N = b % N from hab]

/-- The original inertia projector has period p²−1 on its image.
The proof uses its actual square relation and the same coefficient character. -/
theorem oddCup_inertiaProjector_period (η : G →* (ZMod p)ˣ) (t : G)
    (a : ℕ) (ha : 2 * a = p - 1) (n : ℕ) (w : ZMod p)
    (hu : (t ^ (p + 1)) ^ n = 1) (hw : w * (n : ZMod p) = 1) :
    let i : G →* (ZMod p)[G] := MonoidAlgebra.of (ZMod p) G
    let u := t ^ (p + 1)
    let θ := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : ZMod p)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    i u ^ (p - 1) * E = E ∧ i t ^ ((p + 1) * (p - 1)) * E = E := by
  intro i u θ E
  have hηU : (η u : ZMod p) = (η t : ZMod p) ^ 2 := by
    have hp := (Fact.out : p.Prime).one_lt
    change (η (t ^ (p + 1)) : ZMod p) = _
    rw [map_pow, Units.val_pow_eq_pow_val, show p + 1 = (p - 1) + 2 by omega,
      pow_add, ZMod.pow_card_sub_one_eq_one (Units.ne_zero (η t)), one_mul]
  have hU₂ : i u ^ 2 * E = (η t : ZMod p) ^ 2 • E := by
    rw [← hηU]
    exact square_mul_twistedProjector η u n w hu hw
  have hPower (k : ℕ) : (i u ^ 2) ^ k * E = ((η t : ZMod p) ^ 2) ^ k • E := by
    induction k with
    | zero => rw [pow_zero, one_mul, pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, hU₂, smul_smul,
        pow_succ ((η t : ZMod p) ^ 2) k]
  have hPeriod : i u ^ (p - 1) * E = E := by
    rw [← ha, pow_mul, hPower, ← pow_mul, ha,
      ZMod.pow_card_sub_one_eq_one (Units.ne_zero (η t)), one_smul]
  refine ⟨hPeriod, ?_⟩
  rw [pow_mul, ← map_pow]
  exact hPeriod

/-- For odd residue degree, the actual p^f conjugation becomes the pth-power
conjugation on the SAME inertia projector. No change of Frobenius is made. -/
theorem oddCup_frobeniusPower_eq_prime_on_inertiaProjector
    (η : G →* (ZMod p)ˣ) (s t : G) (hp : Odd p) (f : ℕ) (hf : Odd f)
    (hConj : s * t * s⁻¹ = t ^ (p ^ f))
    (n : ℕ) (w : ZMod p) (hu : (t ^ (p + 1)) ^ n = 1)
    (hw : w * (n : ZMod p) = 1) :
    let i : G →* (ZMod p)[G] := MonoidAlgebra.of (ZMod p) G
    let u := t ^ (p + 1)
    let θ := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : ZMod p)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    ∀ m : ℕ, i (s * t ^ m * s⁻¹) * E = i (t ^ (p * m)) * E := by
  intro i u θ E m
  let a := (p - 1) / 2
  have ha : 2 * a = p - 1 := by
    have h := Nat.two_mul_odd_div_two (Nat.odd_iff.mp hp)
    dsimp only [a]
    omega
  let N := (p + 1) * (p - 1)
  have hPeriod : i t ^ N * E = E :=
    (oddCup_inertiaProjector_period η t a ha n w hu hw).2
  have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hExp : N + 1 = p * p := by
    have he : 1 + N + p = p * p + p := by
      calc
        1 + N + p = (p + 1) * ((p - 1) + 1) := by dsimp only [N]; ring
        _ = p * p + p := by rw [hp₁]; ring
    omega
  have hpMod : Nat.ModEq N (p ^ 2) 1 := by
    change p ^ 2 % N = 1 % N
    rw [pow_two, ← hExp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f = 2 * k + 1 := by
    obtain ⟨k, hk⟩ := hf
    exact ⟨k, by omega⟩
  have hfMod : Nat.ModEq N (p ^ f) p := by
    rw [hk, pow_add, pow_one, pow_mul]
    simpa only [one_pow, one_mul] using (hpMod.pow k).mul_right p
  have hConjPow : s * t ^ m * s⁻¹ = t ^ (p ^ f * m) := by
    rw [← conj_pow, hConj, pow_mul]
  rw [hConjPow, map_pow, map_pow]
  exact pow_mul_eq_of_modEq_fixed (i t) E N hPeriod _ _ (hfMod.mul_right m)

/-- In the subgroup generated by dyadic Frobenius and inertia, both nested projectors
are central. The inertia and the two last ordered factors have their specified square
relations after projection. -/
theorem oddCup_nestedProjector_primePower_facts (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hp : Odd p)
    (hConj : s * t * s⁻¹ = t ^ (p ^ f)) (a : ℕ)
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (w : ZMod p) (hw : w * (n : ZMod p) = 1)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ a) ^ n = 1) :
    let A := (ZMod p)[G]
    let i : G →* A := MonoidAlgebra.of (ZMod p) G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : ZMod p)
    let E (g : G) := w • ∑ j ∈ Finset.range n, θ g ^ j
    let E₁ := E u
    let E₁₂ := E v * E₁
    (∀ x : A, E₁ * x = x * E₁) ∧
    (∀ x : A, E₁₂ * x = x * E₁₂) ∧
    (∀ x : A, (i u * E₁₂) * x = x * (i u * E₁₂)) ∧
    i u ^ 2 * E₁₂ = ((η t : ZMod p) ^ 2) • E₁₂ ∧
    ∀ k : ℕ, i (s * t ^ (a + k)) ^ 2 * E₁₂ =
      (η v : ZMod p) • (i u ^ k * E₁₂) := by
  intro A i u v θ E E₁ E₁₂
  let a₀ := (p - 1) / 2
  have ha₀ : 2 * a₀ = p - 1 := by
    have h := Nat.two_mul_odd_div_two (Nat.odd_iff.mp hp)
    dsimp only [a₀]
    omega
  have hConjPow (j : ℕ) : s * t ^ j * s⁻¹ = t ^ (p ^ f * j) := by
    rw [← conj_pow, hConj, pow_mul]
  have hC₁ : ∀ x : A, E₁ * x = x * E₁ := by
    apply tameQuadraticProjector_primePower_central η s t u f hGen _ _ hn hpn hu w
    · change s * t ^ (p + 1) * s⁻¹ = (t ^ (p + 1)) ^ (p ^ f)
      rw [hConjPow, ← pow_mul, Nat.mul_comm]
    · exact (Commute.refl t).pow_right _
  have hE₁ : E₁ * E₁ = E₁ :=
    (twistedBasisDifference_inverse_off_projector η u n w hu hw).1
  have hEprod (x y : A) : (x * E₁) * (y * E₁) = (x * y) * E₁ := by
    rw [mul_assoc x, ← mul_assoc E₁ y, hC₁ y, mul_assoc y, hE₁, ← mul_assoc]
  have hPow (x : A) (m : ℕ) : x ^ m.succ * E₁ = (x * E₁) ^ m.succ := by
    induction m with
    | zero => rw [pow_one, pow_one]
    | succ m ih =>
      change x ^ (m.succ + 1) * E₁ = (x * E₁) ^ (m.succ + 1)
      calc
        x ^ (m.succ + 1) * E₁ = (x * E₁) * (x * E₁) ^ m.succ := by
          rw [pow_succ' x m.succ, ← hEprod x (x ^ m.succ), ih]
        _ = _ := (pow_succ' (x * E₁) m.succ).symm
  have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hExp : (p + 1) * (p - 1) + 1 = p * p := by
    have h : 1 + (p + 1) * (p - 1) + p = p * p + p := by
      calc
        1 + (p + 1) * (p - 1) + p = (p + 1) * ((p - 1) + 1) := by ring
        _ = p * p + p := by rw [hp₁, add_mul, one_mul]
    omega
  have hηU : (η u : ZMod p) = (η t : ZMod p) ^ 2 := by
    change (η (t ^ (p + 1)) : ZMod p) = _
    have he : p + 1 = (p - 1) + 2 := by omega
    rw [map_pow, Units.val_pow_eq_pow_val, he, pow_add,
      ZMod.pow_card_sub_one_eq_one (Units.ne_zero (η t)), one_mul]
  have hU₂ : i u ^ 2 * E₁ = ((η t : ZMod p) ^ 2) • E₁ := by
    rw [← hηU]
    exact square_mul_twistedProjector η u n w hu hw
  have hPeriod : i u ^ (p - 1) * E₁ = E₁ :=
    (oddCup_inertiaProjector_period η t a₀ ha₀ n w hu hw).1
  have hProjected (m : ℕ) :
      i (s * t ^ m * s⁻¹) * E₁ = i (t ^ (p * m)) * E₁ :=
    oddCup_frobeniusPower_eq_prime_on_inertiaProjector η s t hp f hf hConj n w hu hw m
  have hConjFix (g j : G) (h : i (g * j * g⁻¹) * E₁ = i j * E₁) :
      Commute (i g) (i j * E₁) := by
    have hInv : i g⁻¹ * i g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    change i g * (i j * E₁) = (i j * E₁) * i g
    calc
      i g * (i j * E₁) = ((i g * i j) * E₁) * (i g⁻¹ * i g) := by
        rw [hInv, mul_one, mul_assoc]
      _ = (i (g * j * g⁻¹) * E₁) * i g := by
        simp only [map_mul, mul_assoc]
        apply congrArg (fun y => i g * (i j * y))
        rw [← mul_assoc, hC₁ (i g⁻¹), mul_assoc]
      _ = _ := by rw [h]
  have hUₛ : Commute (i u * E₁) (i s) := by
    apply (hConjFix s u ?_).symm
    have h : i (s * u * s⁻¹) * E₁ = i u ^ p * E₁ := by
      change i (s * t ^ (p + 1) * s⁻¹) * E₁ = i (t ^ (p + 1)) ^ p * E₁
      rw [← map_pow, ← pow_mul, Nat.mul_comm (p + 1) p]
      exact hProjected (p + 1)
    rw [h]
    calc
      i u ^ p * E₁ = i u ^ ((p - 1) + 1) * E₁ := by rw [hp₁]
      _ = _ := by rw [pow_succ', mul_assoc, hPeriod]
  have hU : ∀ x : A, (i u * E₁) * x = x * (i u * E₁) := by
    apply commute_of_generator_pair _ s t hGen hUₛ
    apply Commute.mul_left _ (hC₁ (i t))
    exact ((Commute.refl t).pow_left (p + 1)).map i
  have hConjCorner (g : G) :
      i s * (i g * E₁) * i s⁻¹ = i (s * g * s⁻¹) * E₁ := by
    rw [map_mul, map_mul]
    simp only [mul_assoc]
    rw [hC₁ (i s⁻¹)]
  have hSₜ : Commute (i (s ^ 2) * E₁) (i t) := by
    have hP₁ : i (s * t * s⁻¹) * E₁ = i (t ^ p) * E₁ := by
      simpa only [pow_one, Nat.mul_one] using hProjected 1
    have hfix : i (s ^ 2 * t * (s ^ 2)⁻¹) * E₁ = i t * E₁ := by
      calc
        i (s ^ 2 * t * (s ^ 2)⁻¹) * E₁ =
            i s * (i (s * t * s⁻¹) * E₁) * i s⁻¹ := by
          rw [hConjCorner]
          exact congrArg (fun g : G => i g * E₁) (by simp only [pow_two]; group)
        _ = i s * (i (t ^ p) * E₁) * i s⁻¹ := by rw [hP₁]
        _ = i (s * t ^ p * s⁻¹) * E₁ := hConjCorner (t ^ p)
        _ = i (t ^ (p * p)) * E₁ := hProjected p
        _ = i t * E₁ := by
          rw [← hExp, map_pow, pow_succ', mul_assoc, pow_mul, ← map_pow i t]
          change i t * (i u ^ (p - 1) * E₁) = _
          rw [hPeriod]
    have hc := (hConjFix (s ^ 2) t hfix).eq
    change (i (s ^ 2) * E₁) * i t = i t * (i (s ^ 2) * E₁)
    calc
      (i (s ^ 2) * E₁) * i t = i (s ^ 2) * (i t * E₁) := by rw [mul_assoc, hC₁]
      _ = (i t * E₁) * i (s ^ 2) := hc
      _ = _ := by rw [mul_assoc, hC₁]
  have hS : ∀ x : A, (i (s ^ 2) * E₁) * x = x * (i (s ^ 2) * E₁) := by
    apply commute_of_generator_pair _ s t hGen _ hSₜ
    apply Commute.mul_left _ (hC₁ (i s))
    exact ((Commute.refl s).pow_left 2).map i
  have hSquare (j : ℕ) : i (s * t ^ j) ^ 2 * E₁ = (i (s ^ 2) * E₁) * (i u ^ j) := by
    have h : (s * t ^ j) ^ 2 = (s * t ^ j * s⁻¹) * s ^ 2 * t ^ j := by
      simp only [pow_two]
      group
    have he : p * j + j = (p + 1) * j := by rw [Nat.add_mul, Nat.one_mul]
    have hSfix : (i (s ^ 2) * E₁) * E₁ = i (s ^ 2) * E₁ := by rw [mul_assoc, hE₁]
    calc
      i (s * t ^ j) ^ 2 * E₁ =
          ((i (s * t ^ j * s⁻¹) * E₁) * (i (s ^ 2) * E₁)) * (i (t ^ j) * E₁) := by
        rw [hEprod, hEprod, ← map_mul, ← map_mul, ← map_pow, h]
      _ = (i (s ^ 2) * E₁) * ((i (t ^ (p * j)) * E₁) * (i (t ^ j) * E₁)) := by
        rw [hProjected j, ← hS (i (t ^ (p * j)) * E₁), mul_assoc]
      _ = (i (s ^ 2) * E₁) * (i u ^ j) := by
        rw [hEprod, ← map_mul, ← pow_add, he, pow_mul, map_pow i u,
          ← hC₁ (i u ^ j), ← mul_assoc, hSfix]
  have hV₂ : ∀ x : A, (i v ^ 2 * E₁) * x = x * (i v ^ 2 * E₁) := by
    intro x
    rw [hSquare]
    by_cases hj : a = 0
    · rw [hj, pow_zero, mul_one, hS]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hSfix : (i (s ^ 2) * E₁) * E₁ = i (s ^ 2) * E₁ := by rw [mul_assoc, hE₁]
    have he : (i (s ^ 2) * E₁) * i u ^ j.succ =
        (i (s ^ 2) * E₁) * (i u ^ j.succ * E₁) := by
      rw [← hC₁ (i u ^ _), ← mul_assoc (i (s ^ 2) * E₁), hSfix]
    rw [he, hPow]
    have hs : Commute (i (s ^ 2) * E₁) x := hS x
    have hu : Commute (i u * E₁) x := hU x
    exact (hs.mul_left (hu.pow_left _)).eq
  have hθE : ∀ x : A, (θ v * E₁) * x = x * (θ v * E₁) := by
    intro x
    have he : θ v = (↑(η v)⁻¹ : ZMod p) • i v ^ 2 := by
      rw [← map_pow]
      change MonoidAlgebra.single _ _ = _ • MonoidAlgebra.single _ 1
      rw [MonoidAlgebra.smul_single', mul_one]
    let c : ZMod p := ↑(η v)⁻¹
    have hp : θ v * E₁ = c • (i v ^ 2 * E₁) := by
      rw [he, Algebra.smul_mul_assoc]
    calc
      (θ v * E₁) * x = c • ((i v ^ 2 * E₁) * x) :=
        (congrArg (· * x) hp).trans (Algebra.smul_mul_assoc c (i v ^ 2 * E₁) x)
      _ = c • (x * (i v ^ 2 * E₁)) := congrArg (c • ·) (hV₂ x)
      _ = x * (θ v * E₁) := (Algebra.mul_smul_comm c x (i v ^ 2 * E₁)).symm.trans
        (congrArg (x * ·) hp.symm)
  have hC₁₂ : ∀ x : A, E₁₂ * x = x * E₁₂ := by
    intro x
    change ((w • ∑ j ∈ Finset.range n, θ v ^ j) * E₁) * x =
      x * ((w • ∑ j ∈ Finset.range n, θ v ^ j) * E₁)
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    apply congrArg (w • ·)
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => rw [pow_zero, one_mul, hC₁]
    | succ j =>
      rw [hPow]
      have hc : Commute (θ v * E₁) x := hθE x
      exact (hc.pow_left _).eq
  have hSupp (x : A) : (x * E₁) * E₁₂ = x * E₁₂ := by
    change (x * E₁) * (E v * E₁) = x * (E v * E₁)
    rw [hEprod, mul_assoc]
  have hUterm : ∀ x : A, (i u * E₁₂) * x = x * (i u * E₁₂) := by
    intro x
    rw [← hSupp (i u)]
    have hu : Commute (i u * E₁) x := hU x
    have he : Commute E₁₂ x := hC₁₂ x
    exact (hu.mul_left he).eq
  have hVterm : i v ^ 2 * E₁₂ = (η v : ZMod p) • E₁₂ := by
    change i v ^ 2 * (E v * E₁) = _
    rw [← mul_assoc, square_mul_twistedProjector η v n w hv hw, Algebra.smul_mul_assoc]
  have hWterm (k : ℕ) : i (s * t ^ (a + k)) ^ 2 * E₁₂ =
      (η v : ZMod p) • (i u ^ k * E₁₂) := by
    have he : i (s * t ^ (a + k)) ^ 2 * E₁ = (i v ^ 2 * E₁) * i u ^ k := by
      simp only [hSquare (a + k), show i v ^ 2 * E₁ = _ from hSquare a,
        pow_add (i u) a k, mul_assoc]
    calc
      i (s * t ^ (a + k)) ^ 2 * E₁₂ = (i (s * t ^ (a + k)) ^ 2 * E₁) * E₁₂ :=
        (hSupp _).symm
      _ = (i v ^ 2 * E₁) * (E₁₂ * i u ^ k) := by rw [he, mul_assoc, hC₁₂]
      _ = (i v ^ 2 * E₁₂) * i u ^ k := by rw [← mul_assoc, hSupp]
      _ = _ := by rw [hVterm, Algebra.smul_mul_assoc, hC₁₂]
  have hSupp₁ : E₁ * E₁₂ = E₁₂ := by simpa only [one_mul] using hSupp 1
  refine ⟨hC₁, hC₁₂, hUterm, ?_, hWterm⟩
  rw [← hSupp, hU₂, Algebra.smul_mul_assoc, hSupp₁]

/-- The original adjacent-exponent case uses the same arbitrary-degree nested projectors. -/
theorem oddCup_nestedProjector_facts (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (hConj : s * t * s⁻¹ = t ^ p)
    (a : ℕ) (ha : 2 * a = p - 1) (hSign : (η t) ^ a = -1)
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (w : ZMod p) (hw : w * (n : ZMod p) = 1)
    (hu : (t ^ (p + 1)) ^ n = 1) (hv : (s * t ^ a) ^ n = 1) :
    let A := (ZMod p)[G]
    let i : G →* A := MonoidAlgebra.of (ZMod p) G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : ZMod p)
    let E (g : G) := w • ∑ j ∈ Finset.range n, θ g ^ j
    let E₁ := E u
    let E₁₂ := E v * E₁
    (∀ x : A, E₁ * x = x * E₁) ∧
    (∀ x : A, E₁₂ * x = x * E₁₂) ∧
    (∀ x : A, (i u * E₁₂) * x = x * (i u * E₁₂)) ∧
    i u ^ 2 * E₁₂ = ((η t : ZMod p) ^ 2) • E₁₂ ∧
    i (s * t ^ (a + 1)) ^ 2 * E₁₂ = (-(η s : ZMod p)) • (i u * E₁₂) := by
  intro A i u v θ E E₁ E₁₂
  have hp : Odd p := by
    have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
    exact ⟨a, by omega⟩
  obtain ⟨hC₁, hC₁₂, hU, hU₂, hShift⟩ :=
    oddCup_nestedProjector_primePower_facts η s t hGen 1 (by decide) hp
      (by simpa only [pow_one] using hConj) a n hn hpn w hw hu hv
  refine ⟨hC₁, hC₁₂, hU, hU₂, ?_⟩
  have hηV : (η (s * t ^ a) : ZMod p) = -(η s : ZMod p) := by
    rw [map_mul, map_pow, hSign, mul_neg, mul_one, Units.val_neg]
  simpa only [pow_one, hηV] using hShift 1

end JannsenWingberg
