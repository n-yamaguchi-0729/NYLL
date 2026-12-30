/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Nyll.JannsenWingberg.Cohomology.OddCupTwistedUnit
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame

/-! # Centrality of the dyadic inertia projector -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

private theorem sum_powers_coprime {A : Type*} [Semiring A] {m n : ℕ}
    (hn : 0 < n) (hmn : m.Coprime n) (θ : A) (hθ : θ ^ n = 1) :
    (∑ j ∈ Finset.range n, θ ^ (m * j)) = ∑ j ∈ Finset.range n, θ ^ j := by
  let : NeZero n := ⟨hn.ne'⟩
  let u := ZMod.unitOfCoprime m hmn
  let e : Fin n ≃ Fin n := (ZMod.finEquiv n).toEquiv.trans <|
    (Units.mulLeft u).trans (ZMod.finEquiv n).toEquiv.symm
  have hval (j : Fin n) : (e j).val = (m * j.val) % n := by
    have hv (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rfl
    have he (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
      rw [← hv i, ZMod.natCast_zmod_val]
    rw [← hv (e j)]
    have hm : ZMod.finEquiv n (e j) = (u : ZMod n) * ZMod.finEquiv n j := by
      change (ZMod.finEquiv n).toEquiv
        ((ZMod.finEquiv n).toEquiv.symm ((u : ZMod n) * ZMod.finEquiv n j)) = _
      exact (ZMod.finEquiv n).toEquiv.apply_symm_apply _
    rw [hm, ZMod.coe_unitOfCoprime, he, ← Nat.cast_mul, ZMod.val_natCast]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv e
  intro j
  rw [hval, ← pow_eq_pow_mod _ hθ]

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- If Frobenius acts on inertia by the p^f power map for any residue degree f,
its twisted quadratic averaging projector is central in the finite group ring. -/
theorem tameQuadraticProjector_primePower_central (η : G →* (ZMod p)ˣ) (σ τ u : G) (f : ℕ)
    (hGen : Subgroup.closure ({σ, τ} : Set G) = ⊤)
    (hσ : σ * u * σ⁻¹ = u ^ (p ^ f)) (hτ : Commute τ u)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (hu : u ^ n = 1) (w : ZMod p) :
    let θ : (ZMod p)[G] := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : ZMod p)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    ∀ z, E * z = z * E := by
  classical
  intro θ E
  let A := (ZMod p)[G]
  let i : G →* A := MonoidAlgebra.of (ZMod p) G
  let s : Aˣ := i.toHomUnits σ
  let c : ZMod p := ↑(η u)⁻¹
  have hθ : θ = c • i (u ^ 2) := by
    change MonoidAlgebra.single _ _ = c • MonoidAlgebra.single _ 1
    rw [MonoidAlgebra.smul_single', mul_one]
  have hθn : θ ^ n = 1 := by
    have h := congrArg (fun v : G => (η v : (ZMod p)ˣ)) hu
    rw [map_pow, map_one] at h
    have hc : c ^ n = 1 := by
      change ((↑(η u)⁻¹ : ZMod p) ^ n) = 1
      rw [← Units.val_pow_eq_pow_val, inv_pow, h, inv_one, Units.val_one]
    rw [hθ, smul_pow, hc, one_smul, ← map_pow, ← pow_mul, mul_comm,
      pow_mul, hu, one_pow, map_one]
  have hσθ : (s : A) * θ * (↑s⁻¹ : A) = θ ^ (p ^ f) := by
    have hconj : σ * u ^ 2 * σ⁻¹ = (u ^ 2) ^ (p ^ f) := by
      rw [← conj_pow, hσ, ← pow_mul, Nat.mul_comm (p ^ f), pow_mul]
    rw [hθ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_pow, ZMod.pow_card_pow]
    change c • ((i σ * i (u ^ 2)) * i σ⁻¹) = c • (i (u ^ 2) ^ (p ^ f))
    rw [← map_mul, ← map_mul, ← map_pow, hconj]
  have hσpow (j : ℕ) : (s : A) * θ ^ j * (↑s⁻¹ : A) = θ ^ (p ^ f * j) := by
    rw [← s.conj_pow, hσθ, pow_mul]
  have hσE : (s : A) * E * (↑s⁻¹ : A) = E := by
    change (s : A) * (w • ∑ j ∈ Finset.range n, θ ^ j) * (↑s⁻¹ : A) =
      w • ∑ j ∈ Finset.range n, θ ^ j
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    calc
      (∑ j ∈ Finset.range n, (s : A) * θ ^ j * (↑s⁻¹ : A)) =
          ∑ j ∈ Finset.range n, θ ^ (p ^ f * j) := Finset.sum_congr rfl fun j _ => hσpow j
      _ = _ := sum_powers_coprime hn
        (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpn).pow_left f) θ hθn
  have hσbasis : Commute E (i σ) := by
    change E * (s : A) = (s : A) * E
    calc
      E * (s : A) = ((s : A) * E * (↑s⁻¹ : A)) * (s : A) :=
        congrArg (· * (s : A)) hσE.symm
      _ = (s : A) * E := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hτθ : Commute θ (i τ) := by
    change Commute (MonoidAlgebra.single (u ^ 2) c) (MonoidAlgebra.single τ 1)
    exact MonoidAlgebra.single_commute_single (hτ.symm.pow_left 2) (Commute.one_right c)
  have hτbasis : Commute E (i τ) := by
    change (w • ∑ j ∈ Finset.range n, θ ^ j) * i τ = i τ * (w • ∑ j ∈ Finset.range n, θ ^ j)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hτθ.pow_left j).eq
  have hgroup (g : G) : Commute E (i g) := by
    have hg : g ∈ Subgroup.closure ({σ, τ} : Set G) := by rw [hGen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hσbasis
      · exact hτbasis
    | one => rw [map_one]; exact Commute.one_right E
    | mul g t _ _ hg ht => rw [map_mul]; exact hg.mul_right ht
    | inv g _ hg =>
      change Commute E (↑(i.toHomUnits g⁻¹) : A)
      rw [map_inv]
      exact hg.units_inv_right
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g d =>
    have hd : MonoidAlgebra.single g d = d • i g := by
      change MonoidAlgebra.single g d = d • MonoidAlgebra.single g 1
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hd, Algebra.mul_smul_comm]
    calc
      d • (E * i g) = d • (i g * E) := congrArg (d • ·) (hgroup g).eq
      _ = (d • i g) * E := (Algebra.smul_mul_assoc d (i g) E).symm

/-- Residue degree one is the same finite-field Frobenius construction. -/
theorem tameQuadraticProjector_central (η : G →* (ZMod p)ˣ) (σ τ u : G)
    (hGen : Subgroup.closure ({σ, τ} : Set G) = ⊤)
    (hσ : σ * u * σ⁻¹ = u ^ p) (hτ : Commute τ u)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (hu : u ^ n = 1) (w : ZMod p) :
    let θ : (ZMod p)[G] := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : ZMod p)
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    ∀ z, E * z = z * E := by
  simpa only [pow_one] using
    tameQuadraticProjector_primePower_central η σ τ u 1 hGen
      (by simpa only [pow_one] using hσ) hτ hn hpn hu w

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem conjugate_dyadicInertia {q : ℕ} (σ τ : G)
    (h : σ * τ * σ⁻¹ = τ ^ q) :
    σ * profinitePower τ π₂ * σ⁻¹ = (profinitePower τ π₂) ^ q := by
  let f : G →ₜ* G := ⟨(MulAut.conj σ).toMonoidHom, continuous_of_discreteTopology⟩
  change f (profinitePower τ π₂) = (profinitePower τ π₂) ^ q
  rw [map_profinitePower, ← profinitePower_pow]
  exact congrArg (profinitePower · π₂) h

/-- The first projector in the odd auxiliary word is already central in the full
finite tame group ring, with the period used by the regular cup trace. -/
theorem oddCup_dyadicInertiaProjector_central (η : G →* (ZMod p)ˣ) (σ τ : G)
    (hp : 2 < p) (hGen : Subgroup.closure ({σ, τ} : Set G) = ⊤)
    (h : σ * τ * σ⁻¹ = τ ^ p) :
    let u := (profinitePower τ π₂) ^ (p + 1)
    let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
      Subgroup.zpowers (profinitePower σ π₂) : Subgroup G)
    let n := e * (p - 1)
    let θ : (ZMod p)[G] := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : ZMod p)
    let E := (n : ZMod p)⁻¹ • ∑ j ∈ Finset.range n, θ ^ j
    ∀ z, E * z = z * E := by
  intro u e n θ E
  obtain ⟨he, hpe, hu, _⟩ := primeToPeriod_wildAuxiliary_of_tame_relation p hp σ τ h
  change 0 < e at he
  change ¬ p ∣ e at hpe
  change u ^ e = 1 at hu
  have hPred : 0 < p - 1 := by omega
  have hn : 0 < n := Nat.mul_pos he hPred
  have hpn : ¬ p ∣ n := (Fact.out : p.Prime).not_dvd_mul hpe
    (fun hd => (by omega : ¬ p ≤ p - 1) (Nat.le_of_dvd hPred hd))
  have hun : u ^ n = 1 := by rw [show n = e * (p - 1) from rfl, pow_mul, hu, one_pow]
  have hσ : σ * u * σ⁻¹ = u ^ p := by
    change σ * (profinitePower τ π₂) ^ (p + 1) * σ⁻¹ = _
    rw [← conj_pow, conjugate_dyadicInertia σ τ h, ← pow_mul, Nat.mul_comm p, pow_mul]
  have hτ : Commute τ u := by
    have ht : Commute τ (profinitePower τ π₂) := by
      rw [profinitePower_eq_pow_reduction τ (orderOf_pos τ) (pow_orderOf_eq_one τ)]
      exact (Commute.refl τ).pow_right _
    exact ht.pow_right (p + 1)
  exact tameQuadraticProjector_central η σ τ u hGen hσ hτ hn hpn hun _

private theorem profinitePower_dyadic_eq_of_pow_two (g : G) (k : ℕ)
    (hg : g ^ (2 ^ k) = 1) : profinitePower g π₂ = g := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hπ : zHatToPadicInt q π₂ = 1 := by
    change zHatRingEquivProfiniteIntegerPrimeProduct (primeIdempotent q) q = 1
    simp only [primeIdempotent, RingEquiv.apply_symm_apply, ite_true]
  have hzero : zHatReduction (2 ^ k) (pow_pos (by decide) k) (π₂ - 1) = 0 := by
    change zHatPadicReduction q k (π₂ - 1) = 0
    rw [← toZModPow_zHatToPadicInt, RingHom.comp_apply, map_sub, map_one, hπ,
      sub_self, map_zero]
  calc
    profinitePower g π₂ = profinitePower g (π₂ - 1 + 1) := by rw [sub_add_cancel]
    _ = g := by
      rw [profinitePower_add, profinitePower_eq_one_of_reduction_eq_zero g _ hg hzero,
        profinitePower_one, one_mul]

/-- In the actual finite tame image, dyadic Frobenius acts on dyadic inertia
by the same power as full Frobenius. -/
theorem oddCup_dyadicGenerators_conj {q : ℕ} (σ τ : G)
    (h : σ * τ * σ⁻¹ = τ ^ q) :
    profinitePower σ π₂ * profinitePower τ π₂ * (profinitePower σ π₂)⁻¹ =
      (profinitePower τ π₂) ^ q := by
  let t := profinitePower τ π₂
  let I := Subgroup.zpowers t
  have ht : σ * t * σ⁻¹ = t ^ q := conjugate_dyadicInertia σ τ h
  have hσ : σ ∈ Subgroup.normalizer I := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.zpowers t).map (MulAut.conj σ) = Subgroup.zpowers t
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (σ * t * σ⁻¹) = Subgroup.zpowers t
    rw [ht]
    apply le_antisymm
    · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers _ _)
    · have hc := orderOf_coprime_of_conj_eq_pow (isOfFinOrder_of_finite t) ht
      exact Subgroup.zpowers_le.mpr (mem_zpowers_pow_iff.mpr hc.symm.gcd_eq_one)
  let N : Subgroup G := Subgroup.normalizer I
  let a : N := ⟨σ, hσ⟩
  let i : I := ⟨t, Subgroup.mem_zpowers t⟩
  let : Finite (MulAut I) :=
    Finite.of_injective (fun e : MulAut I => (e : I → I)) DFunLike.coe_injective
  let : TopologicalSpace (MulAut I) := ⊥
  let : DiscreteTopology (MulAut I) := ⟨rfl⟩
  let f : N →ₜ* MulAut I := ⟨I.normalizerMonoidHom, continuous_of_discreteTopology⟩
  let fG : N →ₜ* G := ⟨N.subtype, continuous_subtypeVal⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hI : IsPGroup 2 I := (dyadicTameSubgroup_isPGroup σ τ h).to_le le_sup_left
  have hCard : ∃ k, Nat.card (MulAut I) = 2 ^ k := by
    obtain ⟨k, hk⟩ := hI.exists_card_eq
    rw [IsCyclic.card_mulAut, hk]
    cases k with
    | zero => exact ⟨0, by simp only [pow_zero, Nat.totient_one]⟩
    | succ k => exact ⟨k, by rw [Nat.totient_prime_pow_succ Nat.prime_two]; norm_num⟩
  obtain ⟨k, hk⟩ := hCard
  have hPow : f a ^ (2 ^ k) = 1 := by rw [← hk]; exact pow_card_eq_one'
  have hf : f (profinitePower a π₂) = f a := by
    rw [map_profinitePower, profinitePower_dyadic_eq_of_pow_two (f a) k hPow]
  have hval : (profinitePower a π₂).val = profinitePower σ π₂ :=
    map_profinitePower fG a π₂
  have he := congrArg (fun e : MulAut I => ((e i : I) : G)) hf
  change (profinitePower a π₂).val * t * ((profinitePower a π₂).val)⁻¹ = σ * t * σ⁻¹ at he
  rw [hval] at he
  exact he.trans ht

end JannsenWingberg
