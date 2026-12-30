/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupDyadicProjector
public import Nyll.JannsenWingberg.Cohomology.OddCupTameFiniteImage
public import Nyll.GaloisCohomology.GroupTheory.PrimePowerIdempotentLift
import Mathlib.Algebra.Ring.Int.Parity

/-! # The hyperbolic projection in the full finite tame ring -/

public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The exact skew kernel of the odd auxiliary word has a hyperbolic
projection in the full finite tame group ring. The projection is carried
there by the inclusion of the dyadic subgroup. -/
theorem exists_oddCup_primePower_kernelProjector_finiteTame
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (f : ℕ) (hf : Odd f) (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (hSign : η (profinitePower τ π₂) ^ ((p - 1) / 2) = -1) (a k : ℕ)
    (rV : (ZMod p)ˣ)
    (hrV : (rV : ZMod p) ^ 2 =
      -(η (profinitePower σ π₂ * profinitePower τ π₂ ^ a) : ZMod p)) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ (a + (2 * k + 1))
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let i := MonoidAlgebra.of R G
    let P (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ m
    let b := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) b
    let d := twistedGroupAlgebraStar η q - q
    ∃ e : R[G], e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  intro R s t u v z w n i P b q d
  let H := Subgroup.zpowers t ⊔ Subgroup.zpowers s
  let s₀ : H := ⟨s, (le_sup_right : Subgroup.zpowers s ≤ H) (Subgroup.mem_zpowers s)⟩
  let t₀ : H := ⟨t, (le_sup_left : Subgroup.zpowers t ≤ H) (Subgroup.mem_zpowers t)⟩
  let η₀ := η.comp H.subtype
  have hG : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ hTame
  have hGen : Subgroup.closure ({s₀, t₀} : Set H) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    change Subgroup.closure ({s, t} : Set G) = Subgroup.zpowers t ⊔ Subgroup.zpowers s
    rw [← Set.singleton_union, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
      ← Subgroup.zpowers_eq_closure, sup_comm]
  have hConj : s₀ * t₀ * s₀⁻¹ = t₀ ^ (p ^ f) := Subtype.ext (oddCup_dyadicGenerators_conj σ τ hTame)
  let F := MonoidAlgebra.mapDomainAlgHom R R H.subtype
  have hSingle (g : H) (r : R) :
      F (MonoidAlgebra.single g r) = MonoidAlgebra.single (g : G) r :=
    MonoidAlgebra.mapDomain_single ..
  have hStar (χ : G →* Rˣ) (x : R[H]) :
      F (twistedGroupAlgebraStar (χ.comp H.subtype) x) =
        twistedGroupAlgebraStar χ (F x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g r =>
      rw [twistedGroupAlgebraStar_single, hSingle, hSingle, twistedGroupAlgebraStar_single]
      rfl
  let u₀ := t₀ ^ (p + 1)
  let v₀ := s₀ * t₀ ^ a
  let z₀ := t₀ ^ ((p + 1) / 2)
  let w₀ := s₀ * t₀ ^ (a + (2 * k + 1))
  let i₀ := MonoidAlgebra.of R H
  let P₀ (g : H) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
    MonoidAlgebra.single (g ^ 2) (η₀ g : R) ^ m
  let b₀ := i₀ u₀ + i₀ v₀ * P₀ u₀ + (i₀ w₀ + i₀ z₀) * P₀ v₀ * P₀ u₀
  let q₀ := twistedGroupAlgebraStar (1 : H →* Rˣ) b₀
  let d₀ := twistedGroupAlgebraStar η₀ q₀ - q₀
  have hB : F b₀ = b := by
    have hI (g : H) : F (i₀ g) = i (g : G) := hSingle g 1
    have hP (g : H) : F (P₀ g) = P (g : G) := by
      change F ((n : R)⁻¹ • ∑ m ∈ Finset.range n,
        MonoidAlgebra.single (g ^ 2) (η₀ g : R) ^ m) = _
      simp only [map_smul, map_sum, map_pow, hSingle]
      rfl
    change F (i₀ u₀ + i₀ v₀ * P₀ u₀ + (i₀ w₀ + i₀ z₀) * P₀ v₀ * P₀ u₀) = _
    simp only [map_add, map_mul, hI, hP]
    rfl
  have hQ : F q₀ = q := by
    have hOne : (1 : H →* Rˣ) = (1 : G →* Rˣ).comp H.subtype := rfl
    change F (twistedGroupAlgebraStar (1 : H →* Rˣ) b₀) = _
    rw [hOne, hStar, hB]
  have hD : F d₀ = d := by
    change F (twistedGroupAlgebraStar η₀ q₀ - q₀) = _
    rw [map_sub, hStar η, hQ]
  obtain ⟨e, he, hP⟩ := exists_oddCup_primePower_kernelProjector_dyadic hp hG η₀ s₀ t₀ hGen
    f hf hConj hSign a k rV hrV
  change e * d₀ + d₀ * twistedGroupAlgebraStar η₀ e = d₀ at hP
  have hE := congrArg F he
  have hEq := congrArg F hP
  rw [map_mul] at hE
  rw [map_add, map_mul, map_mul, hD, hStar η] at hEq
  exact ⟨F e, hE, hEq⟩

private theorem odd_sub_of_square_neg_zpow {A : Type*} [CommGroup A] [HasDistribNeg A]
    (x y : A) (a b : ℤ) (ha : IsSquare (-(x * y ^ a)))
    (hb : ¬ IsSquare (-(x * y ^ b))) : Odd (b - a) := by
  apply Int.not_even_iff_odd.mp
  intro hEven
  apply hb
  have hSquare := ha.mul (hEven.isSquare_zpow y)
  have hMul : -(x * y ^ a) * y ^ (b - a) = -(x * y ^ b) := by
    rw [neg_mul, mul_assoc, ← zpow_add, show a + (b - a) = b by omega]
  exact hMul ▸ hSquare

private theorem exists_nat_zpow_representatives_odd {G : Type*} [Group G] [Finite G]
    (t : G) (a b : ℤ) (hOdd : Odd (b - a)) :
    ∃ A k : ℕ, t ^ A = t ^ a ∧ t ^ (A + (2 * k + 1)) = t ^ b := by
  let N := 2 * orderOf t
  have hN : 0 < N := Nat.mul_pos (by decide) (orderOf_pos t)
  have hNZ : 0 < (N : ℤ) := by exact_mod_cast hN
  have hPowN : t ^ N = 1 := by
    change t ^ (2 * orderOf t) = 1
    rw [Nat.mul_comm 2, pow_mul, pow_orderOf_eq_one, one_pow]
  have hTwo : (2 : ℤ) ∣ (N : ℤ) := ⟨(orderOf t : ℤ), rfl⟩
  have hNMod : (N : ℤ) % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp hTwo
  let A := (a % (N : ℤ)).toNat
  let B := (b % (N : ℤ)).toNat + N
  have hACast : (A : ℤ) = a % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hNZ))
  have hBCast : (B : ℤ) = b % (N : ℤ) + N := by
    change (((b % (N : ℤ)).toNat + N : ℕ) : ℤ) = _
    rw [Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg b (ne_of_gt hNZ))]
  have hAN : A < N := Int.natMod_lt (m := a) hN.ne'
  have hAB : A ≤ B := by dsimp only [B]; omega
  have hAParity : (A : ℤ) % 2 = a % 2 := by
    rw [hACast, Int.emod_emod_of_dvd a hTwo]
  have hBParity : (B : ℤ) % 2 = b % 2 := by
    rw [hBCast, Int.add_emod, Int.emod_emod_of_dvd b hTwo, hNMod, add_zero,
      Int.emod_emod]
  have hOddZ : Odd ((B : ℤ) - (A : ℤ)) := by
    apply Int.odd_iff.mpr
    rw [Int.sub_emod, hBParity, hAParity, ← Int.sub_emod]
    exact Int.odd_iff.mp hOdd
  have hOddN : Odd (B - A) := by
    apply (Int.odd_natCast (B - A)).mp
    rw [Nat.cast_sub hAB]
    exact hOddZ
  obtain ⟨k, hk⟩ := hOddN
  have hB : B = A + (2 * k + 1) := by omega
  have hPow (c : ℤ) : t ^ (c % (N : ℤ)).toNat = t ^ c := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c (ne_of_gt hNZ))]
    exact (zpow_eq_zpow_emod' c hPowN).symm
  refine ⟨A, k, hPow a, ?_⟩
  rw [← hB]
  change t ^ ((b % (N : ℤ)).toNat + N) = t ^ b
  rw [pow_add, hPowN, mul_one]
  exact hPow b

private theorem isSquare_dyadicCharacter_ratio
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (η : G →* (ZMod p)ˣ) (g : G) :
    IsSquare (η (profinitePower g π₂) / η g) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hπ : zHatToPadicInt q π₂ = 1 := by
    change zHatRingEquivProfiniteIntegerPrimeProduct (primeIdempotent q) q = 1
    simp only [primeIdempotent, RingEquiv.apply_symm_apply, ite_true]
  have hzero : zHatReduction 2 (by decide) (π₂ - 1) = 0 := by
    change zHatPadicReduction q 1 (π₂ - 1) = 0
    rw [← toZModPow_zHatToPadicInt, RingHom.comp_apply, map_sub, map_one, hπ,
      sub_self, map_zero]
  have hmem : π₂ - 1 ∈ (zHatMulNat 2).toAddMonoidHom.range := by
    rw [zHatMulNat_range_eq_ker_reduction 2 (by decide)]
    exact hzero
  obtain ⟨z, hz⟩ := hmem
  have hPower : profinitePower g (π₂ - 1) = profinitePower g z * profinitePower g z := by
    rw [← hz]
    change profinitePowerHom g ((Multiplicative.ofAdd z) ^ 2) = _
    rw [map_pow, pow_two]
    rfl
  refine ⟨η (profinitePower g z), ?_⟩
  calc
    η (profinitePower g π₂) / η g = η (profinitePower g (π₂ - 1 + 1)) / η g := by
      rw [sub_add_cancel]
    _ = η (profinitePower g z) * η (profinitePower g z) := by
      rw [profinitePower_add, hPower, profinitePower_one, map_mul, map_mul,
        mul_div_cancel_right]

private theorem isSquare_neg_dyadicCharacter_iff
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G]
    (η : G →* (ZMod p)ˣ) (σ τ : G) (a : ℤ) :
    IsSquare (-η (profinitePower σ π₂ * profinitePower τ π₂ ^ a)) ↔
      IsSquare (-η (σ * τ ^ a)) := by
  let ratio := (η (profinitePower σ π₂) / η σ) *
    (η (profinitePower τ π₂) / η τ) ^ a
  have hRatio : IsSquare ratio :=
    (isSquare_dyadicCharacter_ratio η σ).mul ((isSquare_dyadicCharacter_ratio η τ).zpow a)
  have hProduct : η (profinitePower σ π₂ * profinitePower τ π₂ ^ a) =
      η (σ * τ ^ a) * ratio := by
    change η (profinitePower σ π₂ * profinitePower τ π₂ ^ a) =
      η (σ * τ ^ a) * ((η (profinitePower σ π₂) / η σ) *
        (η (profinitePower τ π₂) / η τ) ^ a)
    rw [map_mul, map_mul, map_zpow, map_zpow, div_zpow, div_mul_div_comm,
      mul_div_cancel]
  rw [hProduct, ← neg_mul]
  constructor
  · intro h
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.mul hRatio.inv
  · exact fun h => h.mul hRatio

/-- The specified integer exponents and square classes make the original ordered
odd coefficient a unit and give its hyperbolic projection. The square classes are
those of the original Frobenius and inertia; their ratios with the dyadic values
are proved to be squares. The same dyadic generators and averaging length are
retained when the specified integer exponents are represented by natural numbers. -/
theorem exists_oddCup_integer_kernelProjector_finiteTame
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (f : ℕ) (hf : Odd f) (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (hSign : η τ ^ ((p - 1) / 2) = -1) (a b : ℤ)
    (hSquare : IsSquare (-(η (σ * τ ^ a) : ZMod p)))
    (hnonSquare : ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p))) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ b
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let i := MonoidAlgebra.of R G
    let P (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ m
    let c := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) c
    let d := twistedGroupAlgebraStar η q - q
    IsUnit d ∧ ∃ e : R[G], e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  intro R s t u v z w n i P c q d
  have hSign₂ : η t ^ ((p - 1) / 2) = -1 :=
    dyadicCharacter_pow_eq_neg_one η τ ((p - 1) / 2) hSign
  have hSq : IsSquare (-η (s * t ^ a)) :=
    (isSquare_neg_dyadicCharacter_iff η σ τ a).mpr (Units.isSquare_coe_iff.mp hSquare)
  have hNSq : ¬ IsSquare (-η (s * t ^ b)) := by
    intro h
    apply hnonSquare
    exact Units.isSquare_coe_iff.mpr ((isSquare_neg_dyadicCharacter_iff η σ τ b).mp h)
  have hOdd : Odd (b - a) := by
    apply odd_sub_of_square_neg_zpow (η s) (η t) a b
    · simpa only [map_mul, map_zpow] using hSq
    · simpa only [map_mul, map_zpow] using hNSq
  obtain ⟨A, k, hA, hB⟩ := exists_nat_zpow_representatives_odd t a b hOdd
  obtain ⟨rV, hrV⟩ := hSq.exists_sq
  have hRoot : (rV : ZMod p) ^ 2 = -(η (s * t ^ A) : ZMod p) := by
    rw [hA]
    simpa only [Units.val_neg, Units.val_pow_eq_pow_val] using
      congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) hrV.symm
  have hUnit := (oddCup_primePower_finiteTameCoefficient_units hp η σ τ f
    hf hTame hSign₂ A k 1 1 1 1).2
  have supplied := exists_oddCup_primePower_kernelProjector_finiteTame hp η σ τ f
    hf hTame hSign₂ A k rV hRoot
  change profinitePower τ π₂ ^ A = profinitePower τ π₂ ^ a at hA
  change profinitePower τ π₂ ^ (A + (2 * k + 1)) = profinitePower τ π₂ ^ b at hB
  constructor
  · simpa only [hA, hB] using hUnit
  · simpa only [hA, hB] using supplied

/-- Coefficient reduction sends the original integral odd skew kernel to its
exact residual kernel. The original integer exponents, dyadic generators and
averaging length are unchanged, including the denominator inverse. -/
theorem oddCup_integral_integer_skewKernel_reduction
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G]
    (hp : 2 < p) (m : ℕ) (hm : 0 < m) (η : G →* (ZMod (p ^ m))ˣ)
    (σ τ : G) (f : ℕ) (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f)) (a b : ℤ) :
    let red := ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp η
    let R := ZMod (p ^ m)
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ b
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let i := MonoidAlgebra.of R G
    let P (g : G) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let c := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) c
    let d := twistedGroupAlgebraStar η q - q
    let i₀ := MonoidAlgebra.of (ZMod p) G
    let P₀ (h : G) := (N : ZMod p)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (h ^ 2) (η₀ h : ZMod p) ^ j
    let c₀ := i₀ u + i₀ v * P₀ u + (i₀ w + i₀ z) * P₀ v * P₀ u
    let q₀ := twistedGroupAlgebraStar (1 : G →* (ZMod p)ˣ) c₀
    let d₀ := twistedGroupAlgebraStar η₀ q₀ - q₀
    MonoidAlgebra.primePowerReduction hm G d = d₀ := by
  intro red η₀ R s t u v z w N i P c q d i₀ P₀ c₀ q₀ d₀
  let F := MonoidAlgebra.primePowerReduction (p := p) hm G
  let H : Subgroup G := Subgroup.zpowers t ⊔ Subgroup.zpowers s
  have hH : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ hTame
  have hpCard : ¬ p ∣ Nat.card H := by
    obtain ⟨k, hk⟩ := isPGroup_iff_card_dvd_pow.mp hH
    intro hd
    have hd₂ := (Fact.out : p.Prime).dvd_of_dvd_pow (hd.trans hk)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd₂)
  have hPred : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hpPred : ¬ p ∣ p - 1 := fun hd =>
    (Nat.not_le_of_gt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos))
      (Nat.le_of_dvd hPred hd)
  have hpN : ¬ p ∣ N := (Fact.out : p.Prime).not_dvd_mul hpCard hpPred
  have hCoprime : N.Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN).symm
  have hInverse : red ((N : R)⁻¹) = (N : ZMod p)⁻¹ := by
    have hDen : (N : ZMod p) * red ((N : R)⁻¹) = 1 := by
      rw [← map_natCast red, ← map_mul,
        ZMod.coe_mul_inv_eq_one N (hCoprime.pow_right m), map_one]
    exact (ZMod.inv_eq_of_mul_eq_one p (N : ZMod p) (red ((N : R)⁻¹)) hDen).symm
  have hSingle (h : G) (v : R) : F (MonoidAlgebra.single h v) =
      MonoidAlgebra.single h (red v) := MonoidAlgebra.mapRingHom_single red h v
  have hSmul (v : R) (x : R[G]) : F (v • x) = red v • F x := by
    ext h
    simp only [F, MonoidAlgebra.primePowerReduction_apply, MonoidAlgebra.coeff_smul,
      smul_apply, smul_eq_mul, map_mul]
    rfl
  have hStar (θ : G →* Rˣ) (x : R[G]) :
      F (twistedGroupAlgebraStar θ x) =
        twistedGroupAlgebraStar ((Units.map red.toMonoidHom).comp θ) (F x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single h v =>
      rw [twistedGroupAlgebraStar_single, hSingle, hSingle,
        twistedGroupAlgebraStar_single, map_mul]
      rfl
  have hOne : (Units.map red.toMonoidHom).comp (1 : G →* Rˣ) = 1 := by
    ext h
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
  have hP (h : G) : F (P h) = P₀ h := by
    change F ((N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (h ^ 2) (η h : R) ^ j) = _
    rw [hSmul, hInverse, map_sum]
    apply congrArg ((N : ZMod p)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow, hSingle]
    rfl
  have hC : F c = c₀ := by
    have hI (h : G) : F (i h) = i₀ h := by
      change F (MonoidAlgebra.single h 1) = MonoidAlgebra.single h 1
      rw [hSingle, map_one]
    change F (i u + i v * P u + (i w + i z) * P v * P u) = _
    simp only [map_add, map_mul, hI, hP]
    rfl
  have hQ : F q = q₀ := by
    change F (twistedGroupAlgebraStar (1 : G →* Rˣ) c) = _
    rw [hStar, hOne, hC]
  have hD : F d = d₀ := by
    change F (twistedGroupAlgebraStar η q - q) = _
    rw [map_sub, hStar, hQ]
  exact hD

/-- The original integer-parameter skew kernel is a unit at every positive
prime-power coefficient depth. Its reduction is the same residual kernel with
the original square-class data; the averaging denominator is retained by the
actual coefficient reduction because the dyadic period is prime to `p`. -/
theorem oddCup_integral_integer_skewKernel_isUnit
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G]
    (hp : 2 < p) (m : ℕ) (hm : 0 < m) (η : G →* (ZMod (p ^ m))ˣ)
    (σ τ : G) (f : ℕ) (hf : Odd f) (hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f))
    (a b : ℤ) :
    let red := ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp η
    η₀ τ ^ ((p - 1) / 2) = -1 →
    IsSquare (-(η₀ (σ * τ ^ a) : ZMod p)) →
    ¬ IsSquare (-(η₀ (σ * τ ^ b) : ZMod p)) →
    let R := ZMod (p ^ m)
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ b
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let i := MonoidAlgebra.of R G
    let P (g : G) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ j
    let c := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) c
    let d := twistedGroupAlgebraStar η q - q
    IsUnit d := by
  intro red η₀ hSign hSquare hnonSquare R s t u v z w N i P c q d
  let F := MonoidAlgebra.primePowerReduction (p := p) hm G
  let i₀ := MonoidAlgebra.of (ZMod p) G
  let P₀ (h : G) := (N : ZMod p)⁻¹ • ∑ j ∈ Finset.range N,
    MonoidAlgebra.single (h ^ 2) (η₀ h : ZMod p) ^ j
  let c₀ := i₀ u + i₀ v * P₀ u + (i₀ w + i₀ z) * P₀ v * P₀ u
  let q₀ := twistedGroupAlgebraStar (1 : G →* (ZMod p)ˣ) c₀
  let d₀ := twistedGroupAlgebraStar η₀ q₀ - q₀
  have hUnit₀ : IsUnit d₀ := (exists_oddCup_integer_kernelProjector_finiteTame
    hp η₀ σ τ f hf hTame hSign a b hSquare hnonSquare).1
  have hD : F d = d₀ :=
    oddCup_integral_integer_skewKernel_reduction hp m hm η σ τ f hTame a b
  apply (MonoidAlgebra.primePowerReduction_isUnit_iff hm G
    (Fact.out : p.Prime).ne_zero d).mp
  change IsUnit (F d)
  rw [hD]
  exact hUnit₀

/-- The exact skew kernel of the odd auxiliary word has a hyperbolic
projection in the full finite tame group ring. The projection is carried
there by the inclusion of the dyadic subgroup. -/
theorem exists_oddCup_kernelProjector_finiteTame
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (hp : 2 < p) (η : G →* (ZMod p)ˣ)
    (σ τ : G) (hTame : σ * τ * σ⁻¹ = τ ^ p) (hOrder : orderOf (η τ) = p - 1)
    (hησ : η σ = 1) :
    let R := ZMod p
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let w := s * z
    let n := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) * (p - 1)
    let i := MonoidAlgebra.of R G
    let P (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ m
    let b := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) b
    let d := twistedGroupAlgebraStar η q - q
    ∃ e : R[G], e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  intro R s t u v z w n i P b q d
  have hSign : η t ^ ((p - 1) / 2) = -1 := dyadicCharacter_halfway_pow hp η τ hOrder
  let : TopologicalSpace Rˣ := ⊥
  let : DiscreteTopology Rˣ := ⟨rfl⟩
  let χ : G →ₜ* Rˣ := ⟨η, continuous_of_discreteTopology⟩
  have hηs : η s = 1 := by
    change χ (profinitePower σ π₂) = 1
    rw [map_profinitePower, show χ σ = 1 from hησ, one_profinitePower]
  have hηv : η (s * t ^ ((p - 1) / 2)) = -1 := by
    rw [map_mul, hηs, map_pow, hSign, one_mul]
  have hRoot : ((1 : (ZMod p)ˣ) : ZMod p) ^ 2 = -(η (s * t ^ ((p - 1) / 2)) : ZMod p) := by
    rw [hηv, Units.val_neg, Units.val_one, neg_neg, one_pow]
  have hb : (p - 1) / 2 + (2 * 0 + 1) = (p + 1) / 2 := by omega
  have supplied := exists_oddCup_primePower_kernelProjector_finiteTame hp η σ τ 1
    (by decide) (by simpa only [pow_one] using hTame) hSign ((p - 1) / 2) 0 1 hRoot
  simpa only [hb] using supplied

end JannsenWingberg
