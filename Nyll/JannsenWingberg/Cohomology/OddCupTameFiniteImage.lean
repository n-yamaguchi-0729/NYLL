/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTameUnit
public import Nyll.JannsenWingberg.Cohomology.OddCupSparseComparison

/-! # The sparse coefficient in the full finite tame quotient -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
  [TopologicalSpace G] [DiscreteTopology G]

/-- Passing to the dyadic part preserves an actual character power equal to minus one. -/
theorem dyadicCharacter_pow_eq_neg_one (η : G →* (ZMod p)ˣ) (τ : G) (a : ℕ)
    (hNeg : η τ ^ a = -1) : η (profinitePower τ π₂) ^ a = -1 := by
  let : TopologicalSpace (ZMod p)ˣ := ⊥
  let : DiscreteTopology (ZMod p)ˣ := ⟨rfl⟩
  let f : G →ₜ* (ZMod p)ˣ := ⟨η, continuous_of_discreteTopology⟩
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hπ : zHatToPadicInt q π₂ = 1 := by
    change zHatRingEquivProfiniteIntegerPrimeProduct (primeIdempotent q) q = 1
    simp only [primeIdempotent, RingEquiv.apply_symm_apply, ite_true]
  have hzero : zHatReduction 2 (by decide) (π₂ - 1) = 0 := by
    change zHatPadicReduction q 1 (π₂ - 1) = 0
    rw [← toZModPow_zHatToPadicInt, RingHom.comp_apply, map_sub, map_one, hπ,
      sub_self, map_zero]
  have hpow : (-1 : (ZMod p)ˣ) ^ 2 = 1 := by rw [pow_two, neg_mul_neg, one_mul]
  change f (profinitePower τ π₂) ^ a = -1
  rw [map_profinitePower, ← profinitePower_pow, show f τ ^ a = -1 from hNeg]
  calc
    profinitePower (-1 : (ZMod p)ˣ) π₂ =
        profinitePower (-1 : (ZMod p)ˣ) (π₂ - 1 + 1) := by rw [sub_add_cancel]
    _ = -1 := by
      rw [profinitePower_add, profinitePower_eq_one_of_reduction_eq_zero _ _ hpow hzero,
        profinitePower_one, one_mul]

/-- A primitive inertia character has halfway power `-1` on dyadic inertia. -/
theorem dyadicCharacter_halfway_pow (hp : 2 < p) (η : G →* (ZMod p)ˣ) (τ : G)
    (hOrder : orderOf (η τ) = p - 1) :
    η (profinitePower τ π₂) ^ ((p - 1) / 2) = -1 := by
  let a := (p - 1) / 2
  have ha : 2 * a = p - 1 := by
    have hod := Nat.two_mul_odd_div_two
      (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)))
    dsimp only [a]
    omega
  have hsq : ((η τ : ZMod p) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm a, ha, ZMod.pow_card_sub_one_eq_one (Units.ne_zero (η τ))]
  have hNeg : η τ ^ a = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h | h
    · have hu : η τ ^ a = 1 := Units.ext h
      have hd := orderOf_dvd_of_pow_eq_one hu
      rw [hOrder] at hd
      exact (by omega : ¬ p - 1 ≤ a) (Nat.le_of_dvd (by omega) hd) |>.elim
    · exact h
  exact dyadicCharacter_pow_eq_neg_one η τ a hNeg

/-- For the actual prime-power tame action and nonsquare inertia character, both the sparse
coefficient and the skew difference of the auxiliary kernel are units in the
full finite quotient ring. The comparison takes place in the dyadic subgroup. -/
theorem oddCup_primePower_finiteTameCoefficient_units (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (f : ℕ) (hf : Odd f) (ht : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (hSign : η (profinitePower τ π₂) ^ ((p - 1) / 2) = -1) (a k : ℕ)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let w := s * t ^ (a + (2 * k + 1))
    let z := t ^ ((p + 1) / 2)
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let θ (g : G) : R[G] := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ g ^ j
    let δ (g : G) := MonoidAlgebra.single g (1 : R) -
      twistedGroupAlgebraStar η (MonoidAlgebra.single g 1)
    let i := MonoidAlgebra.of R G
    let A (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let d := i u + i v * A u + (i w + i z) * A v * A u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) d
    IsUnit ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) ∧
    IsUnit (twistedGroupAlgebraStar η q - q) := by
  intro R s t u v w z n θ E δ i A d q
  let H := Subgroup.zpowers t ⊔ Subgroup.zpowers s
  let s₀ : H := ⟨s, (le_sup_right : Subgroup.zpowers s ≤ H) (Subgroup.mem_zpowers s)⟩
  let t₀ : H := ⟨t, (le_sup_left : Subgroup.zpowers t ≤ H) (Subgroup.mem_zpowers t)⟩
  let η₀ : H →* Rˣ := η.comp H.subtype
  have hGen : Subgroup.closure ({s₀, t₀} : Set H) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    change Subgroup.closure ({s, t} : Set G) = Subgroup.zpowers t ⊔ Subgroup.zpowers s
    rw [← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
      ← Subgroup.zpowers_eq_closure, sup_comm]
  have hConj : s₀ * t₀ * s₀⁻¹ = t₀ ^ (p ^ f) :=
    Subtype.ext (oddCup_dyadicGenerators_conj σ τ ht)
  have hG : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ ht
  have he : 0 < Nat.card H := Nat.card_pos
  have hpe : ¬ p ∣ Nat.card H := by
    obtain ⟨ℓ, hℓ⟩ := isPGroup_iff_card_dvd_pow.mp hG
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((Fact.out : p.Prime).dvd_of_dvd_pow (h.trans hℓ)))
  have hPred : 0 < p - 1 := by omega
  have hn : 0 < n := Nat.mul_pos he hPred
  have hpn : ¬ p ∣ n := (Fact.out : p.Prime).not_dvd_mul hpe
    (fun hd => (by omega : ¬ p ≤ p - 1) (Nat.le_of_dvd hPred hd))
  have hPow (g : H) : g ^ n = 1 := by
    change g ^ (Nat.card H * (p - 1)) = 1
    rw [pow_mul, pow_card_eq_one', one_pow]
  have hu₀ : (t₀ ^ (p + 1)) ^ n = 1 := hPow _
  have hv₀ : (s₀ * t₀ ^ a) ^ n = 1 := hPow _
  let F := MonoidAlgebra.mapDomainAlgHom R R H.subtype
  have hSingle (g : H) (x : R) :
      F (MonoidAlgebra.single g x) = MonoidAlgebra.single (g : G) x :=
    MonoidAlgebra.mapDomain_single ..
  let θ₀ (g : H) : R[H] := MonoidAlgebra.single (g ^ 2) (↑(η₀ g)⁻¹ : R)
  let E₀ (g : H) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ₀ g ^ j
  let δ₀ (g : H) := MonoidAlgebra.single g (1 : R) -
    twistedGroupAlgebraStar η₀ (MonoidAlgebra.single g 1)
  have hAverage (g : H) (r : R) :
      F ((n : R)⁻¹ • ∑ j ∈ Finset.range n, MonoidAlgebra.single (g ^ 2) r ^ j) =
        (n : R)⁻¹ • ∑ j ∈ Finset.range n, MonoidAlgebra.single ((g : G) ^ 2) r ^ j := by
    rw [map_smul, map_sum]
    apply congrArg ((n : R)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow, hSingle]
    rfl
  have hProj (g : H) : F (E₀ g) = E (g : G) := hAverage g (↑(η₀ g)⁻¹ : R)
  have hStar (ψ : G →* Rˣ) (x : R[H]) :
      F (twistedGroupAlgebraStar (ψ.comp H.subtype) x) =
        twistedGroupAlgebraStar ψ (F x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g r =>
      rw [twistedGroupAlgebraStar_single, hSingle, hSingle, twistedGroupAlgebraStar_single]
      rfl
  have hSkew (g : H) : F (δ₀ g) = δ (g : G) := by
    change F (MonoidAlgebra.single g 1 - twistedGroupAlgebraStar η₀ (MonoidAlgebra.single g 1)) =
      MonoidAlgebra.single (g : G) 1 - twistedGroupAlgebraStar η (MonoidAlgebra.single (g : G) 1)
    rw [map_sub, hStar η, hSingle]
  let u₀ := t₀ ^ (p + 1)
  let v₀ := s₀ * t₀ ^ a
  let w₀ := s₀ * t₀ ^ (a + (2 * k + 1))
  let z₀ := t₀ ^ ((p + 1) / 2)
  have hUnit := isUnit_oddCup_primePower_tameSparseCoefficient η₀ s₀ t₀ hp hGen
    f hf hConj hSign a k hn hpn
    hu₀ hv₀ c₁ c₂ c₃ c₄
  change IsUnit ((c₁ : R) • δ₀ u₀ + (c₂ : R) • (δ₀ v₀ * E₀ u₀) +
    ((c₃ : R) • δ₀ w₀ + (c₄ : R) • δ₀ z₀) * (E₀ v₀ * E₀ u₀)) at hUnit
  have h := hUnit.map F
  simp only [map_add, map_smul, map_mul, hSkew, hProj] at h
  refine ⟨h, ?_⟩
  have hOdd := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hnorm : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  obtain ⟨hC₁, hCe, _⟩ :=
    oddCup_nestedProjector_primePower_facts η₀ s₀ t₀ hGen f hf hOdd hConj a
      n hn hpn _ hnorm hu₀ hv₀
  have hCompare := twistedAuxiliaryCoefficient_eq_sparse η₀ u₀ v₀ w₀ z₀ n _ hu₀ hv₀ hnorm hC₁ hCe
  have hUnit' := isUnit_oddCup_primePower_tameSparseCoefficient η₀ s₀ t₀ hp hGen
    f hf hConj hSign a k hn hpn hu₀ hv₀
    (η₀ u₀)⁻¹ (η₀ v₀)⁻¹ (η₀ w₀)⁻¹ (η₀ z₀)⁻¹
  let i₀ := MonoidAlgebra.of R H
  let A₀ (g : H) := (n : R)⁻¹ • ∑ j ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) (η₀ g : R) ^ j
  let d₀ := i₀ u₀ + i₀ v₀ * A₀ u₀ + (i₀ w₀ + i₀ z₀) * A₀ v₀ * A₀ u₀
  let q₀ := twistedGroupAlgebraStar (1 : H →* Rˣ) d₀
  have hD : F d₀ = d := by
    have hI (g : H) : F (i₀ g) = i (g : G) := hSingle g 1
    have hA (g : H) : F (A₀ g) = A (g : G) := hAverage g (η₀ g : R)
    change F (i₀ u₀ + i₀ v₀ * A₀ u₀ + (i₀ w₀ + i₀ z₀) * A₀ v₀ * A₀ u₀) = d
    simp only [map_add, map_mul, hI, hA]
    rfl
  have hQ : F q₀ = q := by
    have hone : (1 : H →* Rˣ) = (1 : G →* Rˣ).comp H.subtype := rfl
    change F (twistedGroupAlgebraStar (1 : H →* Rˣ) d₀) = _
    rw [hone, hStar, hD]
  have hUnit₀ : IsUnit (twistedGroupAlgebraStar η₀ q₀ - q₀) := by
    change twistedGroupAlgebraStar η₀ q₀ - q₀ =
      (↑(η₀ u₀)⁻¹ : R) • δ₀ u₀ + (↑(η₀ v₀)⁻¹ : R) • (δ₀ v₀ * E₀ u₀) +
        ((↑(η₀ w₀)⁻¹ : R) • δ₀ w₀ + (↑(η₀ z₀)⁻¹ : R) • δ₀ z₀) * (E₀ v₀ * E₀ u₀)
      at hCompare
    rw [hCompare]
    exact hUnit'
  have h' := hUnit₀.map F
  rwa [map_sub, hStar η, hQ] at h'

/-- For a finite tame tuple and primitive inertia character, both the sparse
coefficient and the skew difference of the auxiliary kernel are units in the
full finite quotient ring. The comparison takes place in the dyadic subgroup. -/
theorem oddCup_finiteTameCoefficient_units (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (ht : σ * τ * σ⁻¹ = τ ^ p) (hOrder : orderOf (η τ) = p - 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let w := s * t ^ ((p + 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let θ (g : G) : R[G] := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ g ^ j
    let δ (g : G) := MonoidAlgebra.single g (1 : R) -
      twistedGroupAlgebraStar η (MonoidAlgebra.single g 1)
    let i := MonoidAlgebra.of R G
    let A (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let d := i u + i v * A u + (i w + i z) * A v * A u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) d
    IsUnit ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) ∧
    IsUnit (twistedGroupAlgebraStar η q - q) := by
  intro R s t u v w z n θ E δ i A d q
  have hb : (p - 1) / 2 + (2 * 0 + 1) = (p + 1) / 2 := by omega
  have supplied := oddCup_primePower_finiteTameCoefficient_units hp η σ τ 1
    (by decide) (by simpa only [pow_one] using ht)
    (dyadicCharacter_halfway_pow hp η τ hOrder) ((p - 1) / 2) 0 c₁ c₂ c₃ c₄
  simpa only [hb] using supplied

/-- For a finite tame tuple and primitive inertia character, the sparse coefficient is
a unit in the full finite quotient ring, with the same averaging lengths as the
regular auxiliary profile. The proof takes place in the actual dyadic subgroup and
extends the unit along its inclusion. -/
theorem isUnit_oddCup_finiteTameSparseCoefficient (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (ht : σ * τ * σ⁻¹ = τ ^ p) (hOrder : orderOf (η τ) = p - 1)
    (c₁ c₂ c₃ c₄ : (ZMod p)ˣ) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let w := s * t ^ ((p + 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let θ (g : G) : R[G] := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let E (g : G) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, θ g ^ j
    let δ (g : G) := MonoidAlgebra.single g (1 : R) -
      twistedGroupAlgebraStar η (MonoidAlgebra.single g 1)
    IsUnit ((c₁ : R) • δ u + (c₂ : R) • (δ v * E u) +
      ((c₃ : R) • δ w + (c₄ : R) • δ z) * (E v * E u)) := by
  exact (oddCup_finiteTameCoefficient_units hp η σ τ ht hOrder c₁ c₂ c₃ c₄).1

end JannsenWingberg
