/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.PGroup
public import Nyll.JannsenWingberg.Presentation.Relators
public import Nyll.JannsenWingberg.Tame.Tame

/-!
# The wild auxiliary word in finite tame images

The dyadic Frobenius and inertia powers generate a finite `2`-group. This
makes the two normalized words in the tame image of the auxiliary word
trivial for odd `p`.
-/

@[expose] public section

namespace JannsenWingberg

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem profinitePower_dyadic_pow (g : G) :
    profinitePower g (primeIdempotent ⟨2, Nat.prime_two⟩) ^
      (2 ^ (orderOf g).factorization 2) = 1 := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have : Fact q.val.Prime := ⟨q.property⟩
  have hπ : primeIdempotent q = primeExponent q 1 := by
    classical
    unfold primeIdempotent primeExponent
    congr 1
    funext r
    by_cases hr : r = q
    · subst r
      simp only [ite_true, dite_true]
    · simp only [ite_eq_right hr, dite_eq_right hr]
  let m := orderOf g
  let k := ordProj[2] m
  let n := ordCompl[2] m
  have hm : m ≠ 0 := (orderOf_pos g).ne'
  have hn : 0 < n := Nat.ordCompl_pos 2 hm
  have hcop : ¬ q.val ∣ n := Nat.not_dvd_ordCompl Nat.prime_two hm
  have hpow : (g ^ k) ^ n = 1 := by
    rw [← pow_mul]
    change g ^ (ordProj[2] m * ordCompl[2] m) = 1
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact pow_orderOf_eq_one g
  rw [← profinitePower_pow, hπ]
  exact profinitePower_eq_one_of_reduction_eq_zero _ hn hpow
    (zHatReduction_primeExponent_eq_zero q hn hcop _)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
private theorem zpowers_isTwoGroup_of_pow (g : G) {k : ℕ} (h : g ^ (2 ^ k) = 1) :
    IsPGroup 2 (Subgroup.zpowers g) := by
  intro x
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp x.property
  refine ⟨k, Subtype.ext ?_⟩
  change x.val ^ (2 ^ k) = 1
  rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

private theorem curlyWord_one_of_order_primeTo
    (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ) (t : G) (ht : ¬ p ∣ orderOf t) :
    curlyWord p h 1 t = 1 := by
  have hnorm : profinitePower t (normExponent p) = 1 :=
    profinitePower_eq_one_of_reduction_eq_zero t (orderOf_pos t) (pow_orderOf_eq_one t)
      (zHatReduction_primeExponent_eq_zero ⟨p, Fact.out⟩ (orderOf_pos t) ht _)
  simp only [curlyWord, padicPower, one_profinitePower, one_mul, List.map_const',
    List.length_range, List.prod_replicate, profinitePower_pow, hnorm, one_pow]

/-- In a finite tame tuple, the two dyadic generator powers generate a finite `2`-group. -/
theorem dyadicTameSubgroup_isPGroup {q : ℕ} (σ τ : G) (ht : σ * τ * σ⁻¹ = τ ^ q) :
    IsPGroup 2 (Subgroup.zpowers (profinitePower τ π₂) ⊔
      Subgroup.zpowers (profinitePower σ π₂) : Subgroup G) := by
  let π := π₂
  let σ₂ := profinitePower σ π
  let τ₂ := profinitePower τ π
  let S := Subgroup.zpowers σ₂
  let I := Subgroup.zpowers τ₂
  have hS : IsPGroup 2 S := zpowers_isTwoGroup_of_pow _ (profinitePower_dyadic_pow σ)
  have hI : IsPGroup 2 I := zpowers_isTwoGroup_of_pow _ (profinitePower_dyadic_pow τ)
  let conjσ : G →ₜ* G :=
    ⟨(MulAut.conj σ).toMonoidHom, continuous_of_discreteTopology⟩
  have hConj : σ * τ₂ * σ⁻¹ = τ₂ ^ q := by
    change conjσ (profinitePower τ π) = (profinitePower τ π) ^ q
    rw [map_profinitePower, ← profinitePower_pow]
    exact congrArg (fun t => profinitePower t π) ht
  have hσ : σ ∈ Subgroup.normalizer I := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.zpowers τ₂).map (MulAut.conj σ) = Subgroup.zpowers τ₂
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (σ * τ₂ * σ⁻¹) = Subgroup.zpowers τ₂
    rw [hConj]
    apply le_antisymm
    · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers _ _)
    · have hc := orderOf_coprime_of_conj_eq_pow
        (isOfFinOrder_of_finite τ₂) hConj
      exact Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hc.symm.gcd_eq_one)
  have hσ₂ : σ₂ ∈ Subgroup.normalizer I := by
    change profinitePower σ π ∈ Subgroup.normalizer I
    rw [profinitePower_eq_pow_reduction σ (orderOf_pos σ) (pow_orderOf_eq_one σ)]
    exact (Subgroup.normalizer (I : Set G)).pow_mem hσ _
  exact hI.to_sup_of_normal_left' hS (Subgroup.zpowers_le.mpr hσ₂)

/-- The order of the dyadic tame subgroup is a common prime-to-`p` period for
the actual two averaging elements of the odd auxiliary word. -/
theorem primeToPeriod_wildAuxiliary_of_tame_relation (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (σ τ : G) (ht : σ * τ * σ⁻¹ = τ ^ p) :
    let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
      Subgroup.zpowers (profinitePower σ π₂) : Subgroup G)
    0 < e ∧ ¬ p ∣ e ∧ ((profinitePower τ π₂) ^ (p + 1)) ^ e = 1 ∧
      (profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)) ^ e = 1 := by
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let I := Subgroup.zpowers τ₂
  let S := Subgroup.zpowers σ₂
  let H := I ⊔ S
  have hH : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ ht
  obtain ⟨k, hk⟩ := isPGroup_iff_card_dvd_pow.mp hH
  have hpe : ¬ p ∣ Nat.card H := by
    intro hd
    have hdiv := (Fact.out : p.Prime).dvd_of_dvd_pow (hd.trans hk)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hdiv)
  have hIH : I ≤ H := le_sup_left
  have hSH : S ≤ H := le_sup_right
  have ha : τ₂ ^ (p + 1) ∈ H := hIH (Subgroup.npow_mem_zpowers _ _)
  have hb : σ₂ * τ₂ ^ ((p - 1) / 2) ∈ H :=
    H.mul_mem (hSH (Subgroup.mem_zpowers σ₂)) (hIH (Subgroup.npow_mem_zpowers _ _))
  exact ⟨Nat.card_pos, hpe,
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, ha⟩ : H))),
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hb⟩ : H)))⟩

/-- The image of the auxiliary word with the wild input killed is trivial
in each finite tame tuple. -/
theorem wildAuxiliary_one_of_tame_relation (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (h : ℤ_[p]ˣ) (σ τ : G) (ht : σ * τ * σ⁻¹ = τ ^ p) :
    wildAuxiliary p h σ τ 1 = 1 := by
  obtain ⟨_, hpe, hU, hV⟩ := primeToPeriod_wildAuxiliary_of_tame_relation p hp σ τ ht
  have haCurly (b : ℤ_[p]ˣ) : curlyWord p b 1 ((profinitePower τ π₂) ^ (p + 1)) = 1 :=
    curlyWord_one_of_order_primeTo p b _
      (fun hd => hpe (hd.trans (orderOf_dvd_of_pow_eq_one hU)))
  have hbCurly (b : ℤ_[p]ˣ) :
      curlyWord p b 1 (profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)) = 1 :=
    curlyWord_one_of_order_primeTo p b _
      (fun hd => hpe (hd.trans (orderOf_dvd_of_pow_eq_one hV)))
  unfold wildAuxiliary
  change _ = (1 : G)
  simp only [haCurly, hbCurly, mul_one, mul_inv_cancel]

end JannsenWingberg
