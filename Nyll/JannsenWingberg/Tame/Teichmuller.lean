/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.ZMod
public import Nyll.ValuedFieldTheory.LocalField.Padic.Teichmuller
public import Nyll.ValuedFieldTheory.LocalField.Padic.TeichmullerReduction
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerCore
public import Nyll.JannsenWingberg.Tame.Tame
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.JannsenWingberg.Tame.TamePresentation

/-!
# Teichmüller exponents over the p-adic rationals

A generator of the residue-field units has a Teichmüller lift of the same exact
order. This supplies a primitive exponent for a tame inertia generator acting
on the `p`-th roots of unity.
-/

@[expose] public section

namespace JannsenWingberg

open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open scoped BigOperators

/-- A Teichmüller lift has the same multiplicative order as its residue. -/
theorem orderOf_teichmullerUnits (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    orderOf (teichmullerUnits p u) = orderOf u := by
  have hsection : Function.LeftInverse (Units.map PadicInt.toZMod.toMonoidHom)
      (teichmullerUnits p) := toZMod_teichmullerUnits p
  exact orderOf_injective (teichmullerUnits p) hsection.injective u

/-- The p-adic units contain a Teichmüller representative of exact order `p - 1`.
Its residue generates the multiplicative group of the residue field. -/
theorem exists_teichmullerUnits_orderOf_eq (p : ℕ) [Fact p.Prime] :
    ∃ u : (ZMod p)ˣ, orderOf (teichmullerUnits p u) = p - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨u, ?_⟩
  calc
    orderOf (teichmullerUnits p u) = orderOf u := orderOf_teichmullerUnits p u
    _ = Nat.card (ZMod p)ˣ := hu
    _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
    _ = p.totient := ZMod.card_units_eq_totient p
    _ = p - 1 := Nat.totient_prime (Fact.out : p.Prime)

private theorem pow_half_sub_one_eq_neg_one_of_isPrimitiveRoot {R : Type*}
    [CommRing R] [IsDomain R] {p : ℕ} (hp : p.Prime) (hpTwo : p ≠ 2)
    {h : R} (hprimitive : IsPrimitiveRoot h (p - 1)) :
    h ^ ((p - 1) / 2) = -1 := by
  have hpos : orderOf h ≠ 0 := by
    rw [← hprimitive.eq_orderOf]
    exact Nat.sub_ne_zero_of_lt hp.one_lt
  have heven : 2 ∣ orderOf h := by
    rw [← hprimitive.eq_orderOf]
    exact ⟨p / 2, (Nat.two_mul_odd_div_two (Nat.odd_iff.mp (hp.odd_of_ne_two hpTwo))).symm⟩
  have hhalf : orderOf (h ^ ((p - 1) / 2)) = 2 := by
    rw [hprimitive.eq_orderOf]
    exact orderOf_pow_orderOf_div hpos heven
  exact IsPrimitiveRoot.eq_neg_one_of_two_right (IsPrimitiveRoot.iff_orderOf.mpr hhalf)

/-- The halfway power of a primitive Teichmüller unit is `-1` for odd `p`. -/
theorem pow_half_sub_one_eq_neg_one_of_orderOf_eq (p : ℕ) [Fact p.Prime]
    (hpTwo : p ≠ 2) {h : ℤ_[p]ˣ} (horder : orderOf h = p - 1) :
    (h : ℤ_[p]) ^ ((p - 1) / 2) = -1 :=
  pow_half_sub_one_eq_neg_one_of_isPrimitiveRoot Fact.out hpTwo
    (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr horder))

/-- When the marked Frobenius has cyclotomic value `1`, the exponents
`(p - 1) / 2` and `(p + 1) / 2` give the required square and nonsquare. -/
theorem normalized_exponents_square_nonsquare (p : ℕ) [Fact p.Prime]
    (hpTwo : p ≠ 2) {u : (ZMod p)ˣ} (horder : orderOf u = p - 1) :
    IsSquare (-((u : ZMod p) ^ ((p - 1) / 2))) ∧
      ¬ IsSquare (-((u : ZMod p) ^ ((p + 1) / 2))) := by
  have hp : p.Prime := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hhalf : (u : ZMod p) ^ ((p - 1) / 2) = -1 :=
    pow_half_sub_one_eq_neg_one_of_isPrimitiveRoot hp hpTwo
      (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr horder))
  have hstep : (p + 1) / 2 = (p - 1) / 2 + 1 := by
    have hpPos := hp.pos
    omega
  rw [hstep, pow_succ, hhalf, neg_neg, neg_one_mul, neg_neg]
  refine ⟨IsSquare.one, ?_⟩
  intro hsquare
  have hpow := (FiniteField.isSquare_iff hchar (Units.ne_zero u)).mp hsquare
  have hdouble := Nat.two_mul_odd_div_two (Nat.odd_iff.mp (hp.odd_of_ne_two hpTwo))
  have hindex : p / 2 = (p - 1) / 2 := by omega
  rw [ZMod.card, hindex, hhalf] at hpow
  exact Ring.neg_one_ne_one_of_char_ne_two hchar hpow

/-- If the original inertia value is a nonsquare, one of the exponents
`0` and `1` makes the negative Frobenius value a square and the other makes
it a nonsquare. No normalization of the original Frobenius character is needed. -/
theorem exists_exponents_square_nonsquare (p : ℕ) [Fact p.Prime]
    (hpTwo : p ≠ 2) {G : Type*} [Group G] (η : G →* (ZMod p)ˣ) (σ τ : G)
    (hτ : ¬ IsSquare (η τ : ZMod p)) :
    ∃ a b : ℤ, IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p)) := by
  let q : ZMod p := -(η σ : ZMod p)
  let u : ZMod p := (η τ : ZMod p)
  have hq0 : q ≠ 0 := neg_ne_zero.mpr (Units.ne_zero (η σ))
  have hu0 : u ≠ 0 := Units.ne_zero (η τ)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hupow : u ^ (Fintype.card (ZMod p) / 2) = -1 :=
    (FiniteField.pow_dichotomy hchar hu0).resolve_left
      (fun h => hτ ((FiniteField.isSquare_iff hchar hu0).mpr h))
  have hmul : -(η (σ * τ ^ (1 : ℤ)) : ZMod p) = q * u := by
    dsimp only [q, u]
    rw [zpow_one, map_mul, Units.val_mul, neg_mul]
  by_cases hq : IsSquare q
  · refine ⟨0, 1, ?_, ?_⟩
    · simpa only [q, zpow_zero, mul_one] using hq
    · rw [hmul]
      intro hqu
      have hpow := (FiniteField.isSquare_iff hchar (mul_ne_zero hq0 hu0)).mp hqu
      rw [mul_pow, (FiniteField.isSquare_iff hchar hq0).mp hq, hupow, one_mul]
        at hpow
      exact Ring.neg_one_ne_one_of_char_ne_two hchar hpow
  · have hqpow : q ^ (Fintype.card (ZMod p) / 2) = -1 :=
      (FiniteField.pow_dichotomy hchar hq0).resolve_left
        (fun h => hq ((FiniteField.isSquare_iff hchar hq0).mpr h))
    refine ⟨1, 0, ?_, ?_⟩
    · rw [hmul]
      apply (FiniteField.isSquare_iff hchar (mul_ne_zero hq0 hu0)).mpr
      rw [mul_pow, hqpow, hupow, neg_one_mul, neg_neg]
    · simpa only [q, zpow_zero, mul_one] using hq

/-- The original full tame character has a global set-theoretic inverse lift
with the selected Frobenius lift and the exact Teichmüller values on every
integer inertia power. No continuity or homomorphism condition is imposed
on this lift. -/
theorem exists_marked_inverse_character_lift (p depth q : ℕ) [Fact p.Prime]
    (hDepth : 0 < depth)
    (χ : TamePresentation.Carrier q →* (ZMod (p ^ depth))ˣ)
    (hχτ : χ (TamePresentation.tau q) ^ (p - 1) = 1)
    (g : ℤ_[p]ˣ)
    (hg : Units.map (PadicInt.toZModPow depth).toMonoidHom g =
      χ (TamePresentation.sigma q)) :
    let res := ZMod.unitsMap (dvd_pow_self p hDepth.ne')
    let h := teichmullerUnits p (res (χ (TamePresentation.tau q)))
    ∃ β : TamePresentation.Carrier q → ℤ_[p]ˣ,
      (∀ t, Units.map (PadicInt.toZModPow depth).toMonoidHom (β t) = (χ t)⁻¹) ∧
      β (TamePresentation.sigma q) = g⁻¹ ∧
      ∀ j : ℤ, β (TamePresentation.tau q ^ j) = h ^ (-j) := by
  classical
  intro res h
  let red := Units.map (PadicInt.toZModPow (p := p) depth).toMonoidHom
  let H : TamePresentation.Carrier q →* ℤ_[p]ˣ :=
    (teichmullerUnits p).comp (res.comp χ)
  have hInertia (t : TamePresentation.Carrier q)
      (ht : t ∈ Subgroup.zpowers (TamePresentation.tau q)) : red (H t) = χ t := by
    have hτ : red (H (TamePresentation.tau q)) = χ (TamePresentation.tau q) := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hDepth.ne'
      exact toZModPow_teichmullerUnits_eq p s (χ (TamePresentation.tau q)) hχτ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    simpa only [map_zpow] using congrArg (fun u : (ZMod (p ^ depth))ˣ => u ^ j) hτ
  have hSigma : TamePresentation.sigma q ∉ Subgroup.zpowers (TamePresentation.tau q) := by
    intro ht
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ht
    have hDegree := congrArg (TamePresentation.degree q) hj
    rw [map_zpow, TamePresentation.degree_tau, one_zpow,
      TamePresentation.degree_sigma] at hDegree
    have hz : (0 : ClassFormation.ZHat) = 1 := congrArg Multiplicative.toAdd hDegree
    have htwo := congrArg (ClassFormation.zHatReduction 2 (by decide)) hz
    rw [map_zero, ClassFormation.zHatReduction_one] at htwo
    exact zero_ne_one htwo
  have : Fact (1 < p ^ depth) :=
    ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hDepth.ne'⟩
  have hSurj : Function.Surjective (PadicInt.toZModPow (p := p) depth) :=
    ZMod.ringHom_surjective _
  have hUnits : Function.Surjective red :=
    IsLocalRing.surjective_units_map_of_local_ringHom
      (PadicInt.toZModPow depth) hSurj (IsLocalHom.of_surjective _ hSurj)
  choose lift hLift using hUnits
  let β (t : TamePresentation.Carrier q) : ℤ_[p]ˣ :=
    if t = TamePresentation.sigma q then g⁻¹
    else if t ∈ Subgroup.zpowers (TamePresentation.tau q) then (H t)⁻¹
    else lift ((χ t)⁻¹)
  refine ⟨β, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = TamePresentation.sigma q
    · subst t
      dsimp only [β]
      rw [ite_eq_left rfl, map_inv, hg]
    · by_cases hi : t ∈ Subgroup.zpowers (TamePresentation.tau q)
      · dsimp only [β]
        rw [ite_eq_right ht, ite_eq_left hi, map_inv, hInertia t hi]
      · dsimp only [β]
        rw [ite_eq_right ht, ite_eq_right hi]
        exact hLift ((χ t)⁻¹)
  · dsimp only [β]
    rw [ite_eq_left rfl]
  · intro j
    have ht : TamePresentation.tau q ^ j ≠ TamePresentation.sigma q :=
      fun heq => hSigma (heq ▸ Subgroup.zpow_mem_zpowers (TamePresentation.tau q) j)
    dsimp only [β]
    rw [ite_eq_right ht, ite_eq_left (Subgroup.zpow_mem_zpowers _ j), map_zpow]
    change (h ^ j)⁻¹ = h ^ (-j)
    exact (zpow_neg h j).symm

/-- The original tame relation makes every positive prime-power character
value at inertia a root of order dividing `p - 1`. -/
theorem tame_character_inertia_pow_pred_eq_one (p f depth : ℕ) [Fact p.Prime]
    (hf : 0 < f) (hDepth : 0 < depth)
    (χ : TamePresentation.Carrier (p ^ f) →* (ZMod (p ^ depth))ˣ) :
    χ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hDepth.ne'
  have hp : p.Prime := Fact.out
  have hCoprime : (orderOf (χ (TamePresentation.tau (p ^ f)))).Coprime p :=
    (orderOf_map_coprime_of_tame_relation χ (TamePresentation.relation (p ^ f))).of_dvd_right
      (dvd_pow_self p hf.ne')
  have hOrder := orderOf_dvd_natCard (χ (TamePresentation.tau (p ^ f)))
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp] at hOrder
  exact orderOf_dvd_iff_pow_eq_one.mp ((hCoprime.pow_right s).dvd_of_dvd_mul_left hOrder)

/-- The selected Frobenius lift and original Teichmüller inertia value define
one continuous tame character at every higher prime-power precision. Its
reduction is the supplied character, with no normalization of Frobenius. -/
theorem exists_marked_tame_character_lift (p f depth m : ℕ) [Fact p.Prime]
    (hf : 0 < f) (hDepth : 0 < depth) (hDepthM : depth ≤ m)
    (χ : TamePresentation.Carrier (p ^ f) →ₜ* (ZMod (p ^ depth))ˣ)
    (g : ℤ_[p]ˣ)
    (hg : Units.map (PadicInt.toZModPow depth).toMonoidHom g =
      χ (TamePresentation.sigma (p ^ f))) :
    let res := ZMod.unitsMap (dvd_pow_self p hDepth.ne')
    let h := teichmullerUnits p (res (χ (TamePresentation.tau (p ^ f))))
    ∃ ψ : TamePresentation.Carrier (p ^ f) →ₜ* (ZMod (p ^ m))ˣ,
      (∀ t, ZMod.unitsMap (Nat.pow_dvd_pow p hDepthM) (ψ t) = χ t) ∧
      ψ (TamePresentation.sigma (p ^ f)) =
        Units.map (PadicInt.toZModPow m).toMonoidHom g ∧
      ψ (TamePresentation.tau (p ^ f)) =
        Units.map (PadicInt.toZModPow m).toMonoidHom h := by
  intro res h
  let r := Units.map (PadicInt.toZModPow (p := p) m).toMonoidHom
  let s := r g
  let t := r h
  have ht : t ^ (p - 1) = 1 := by
    change r h ^ (p - 1) = 1
    rw [← map_pow, teichmullerUnits_pow, map_one]
  have hDiv : p - 1 ∣ p ^ f - 1 := by
    simpa only [pow_one] using
      (Nat.pow_sub_one_dvd_pow_sub_one_iff (Fact.out : p.Prime).one_lt).mpr (one_dvd f)
  have hPower : t ^ (p ^ f - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one ht).trans hDiv)
  have htq : t ^ (p ^ f) = t := by
    calc
      t ^ (p ^ f) = t ^ ((p ^ f - 1) + 1) :=
        congrArg (fun j : ℕ => t ^ j) (Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos f)).symm
      _ = t := by rw [pow_succ, hPower, one_mul]
  have hRelation : s * t * s⁻¹ = t ^ (p ^ f) := by
    rw [mul_comm s t, mul_assoc, mul_inv_cancel, mul_one, htq]
  let ψ := TamePresentation.lift (p ^ f) s t hRelation
  have hσ : ψ (TamePresentation.sigma (p ^ f)) = s :=
    TamePresentation.lift_sigma (p ^ f) s t hRelation
  have hτ : ψ (TamePresentation.tau (p ^ f)) = t :=
    TamePresentation.lift_tau (p ^ f) s t hRelation
  let red := ZMod.unitsMap (Nat.pow_dvd_pow p hDepthM)
  let reduce : (ZMod (p ^ m))ˣ →ₜ* (ZMod (p ^ depth))ˣ :=
    ⟨red, continuous_of_discreteTopology⟩
  have hReduction (v : ℤ_[p]ˣ) : red (r v) =
      Units.map (PadicInt.toZModPow depth).toMonoidHom v := by
    apply Units.ext
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow depth m hDepthM) (v : ℤ_[p])
  have hInertia : Units.map (PadicInt.toZModPow depth).toMonoidHom h =
      χ (TamePresentation.tau (p ^ f)) := by
    have hχτ := tame_character_inertia_pow_pred_eq_one p f depth hf hDepth χ.toMonoidHom
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hDepth.ne'
    exact toZModPow_teichmullerUnits_eq p k (χ (TamePresentation.tau (p ^ f))) hχτ
  have hReduce : reduce.comp ψ = χ := by
    apply TamePresentation.hom_ext
    · change red (ψ (TamePresentation.sigma (p ^ f))) = χ (TamePresentation.sigma (p ^ f))
      rw [hσ, hReduction, hg]
    · change red (ψ (TamePresentation.tau (p ^ f))) = χ (TamePresentation.tau (p ^ f))
      rw [hτ, hReduction, hInertia]
  exact ⟨ψ, fun z => DFunLike.congr_fun hReduce z, hσ, hτ⟩

/-- The powers from one through `p - 1` of a primitive Teichmüller unit
sum to zero in the p-adic integers. -/
theorem sum_pow_eq_zero_of_orderOf_eq (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {h : ℤ_[p]ˣ} (horder : orderOf h = p - 1) :
    (∑ i ∈ Finset.range (p - 1), (h : ℤ_[p]) ^ (i + 1)) = 0 := by
  have hprimitive : IsPrimitiveRoot (h : ℤ_[p]) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr horder)
  calc
    (∑ i ∈ Finset.range (p - 1), (h : ℤ_[p]) ^ (i + 1)) =
        (∑ i ∈ Finset.range (p - 1), (h : ℤ_[p]) ^ i) * (h : ℤ_[p]) := by
      simp only [pow_succ, Finset.sum_mul]
    _ = 0 := by rw [hprimitive.geom_sum_eq_zero (by omega), zero_mul]

end JannsenWingberg

end
