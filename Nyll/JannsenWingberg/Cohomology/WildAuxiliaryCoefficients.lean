/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Nat.Totient
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation

/-!
# The ordered auxiliary coefficients over `ℚ_p`

The auxiliary word on the additive coefficient subgroup of a finite semidirect
product is the sum of four translates. Its second term uses the normalized
average for the dyadic inertia power, and its third and fourth terms use the
successive averages for that element and the dyadic Frobenius–inertia product.
-/

@[expose] public section

namespace JannsenWingberg

open ClassFormation

variable (p s : ℕ) [Fact p.Prime]

local notation "R[" p ", " s "]" => ZMod (p ^ s)

variable {B Δ : Type*} [AddCommGroup B] [Module (R[p, s]) B] [Group Δ]
variable (ρ : Δ →* B ≃ₗ[R[p, s]] B)

local notation "E[" ρ "]" => SemidirectProduct _ _ (multiplicativeLinearAction ρ)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable [TopologicalSpace Δ] [Finite Δ] [DiscreteTopology Δ]
variable [TopologicalSpace E[ρ]] [Finite E[ρ]] [DiscreteTopology E[ρ]]

/-- The four ordered factors of the actual wild auxiliary word give the four
displayed translates in the coefficient module. A common prime-to-`p` period
of the two averaging elements can be multiplied by `p - 1` to serve as a
period of their cyclotomic coefficients as well. -/
theorem wildAuxiliary_eq_weightedInertiaAverages
    (h : ℤ_[p]ˣ) (hm : h ^ (p - 1) = 1) (σ τ : Δ) (x : B)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e)
    (hU : ((profinitePower τ π₂) ^ (p + 1)) ^ e = 1)
    (hV : (profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)) ^ e = 1) :
    let σ₂ := profinitePower σ π₂
    let τ₂ := profinitePower τ π₂
    let U := τ₂ ^ (p + 1)
    let V := σ₂ * τ₂ ^ ((p - 1) / 2)
    let Z := τ₂ ^ ((p + 1) / 2)
    let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
    let b₁ := PadicInt.toZModPow s (↑((h₂⁻¹) ^ (p + 1)) : ℤ_[p])
    let b₂ := PadicInt.toZModPow s (↑((h₂⁻¹) ^ ((p - 1) / 2)) : ℤ_[p])
    let n := e * (p - 1)
    let d := ((n : R[p, s])⁻¹)
    let u := weightedInertiaAverage ρ b₁ (U ^ 2) n d x
    let v := weightedInertiaAverage ρ b₂ (V ^ 2) n d u
    wildAuxiliary p h (SemidirectProduct.inr σ : E[ρ]) (SemidirectProduct.inr τ)
      (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (ρ U x + ρ V u + ρ (σ₂ * Z) v + ρ Z v)) := by
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let U := τ₂ ^ (p + 1)
  let V := σ₂ * τ₂ ^ ((p - 1) / 2)
  let Z := τ₂ ^ ((p + 1) / 2)
  let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
  let red : ℤ_[p] →+* R[p, s] := PadicInt.toZModPow s
  let n := e * (p - 1)
  let d := ((n : R[p, s])⁻¹)
  let β (m : ℕ) := (h₂⁻¹) ^ m
  let A (a : ℤ_[p]ˣ) (t : Δ) (z : B) :=
    weightedInertiaAverage ρ (red (↑a : ℤ_[p])) (t ^ 2) n d z
  let u := A (β (p + 1)) U x
  let v := A (β ((p - 1) / 2)) V u
  let i : Multiplicative B →* E[ρ] := SemidirectProduct.inl
  let j : Δ →* E[ρ] := SemidirectProduct.inr
  let jₜ : Δ →ₜ* E[ρ] := ⟨j, continuous_of_discreteTopology⟩
  have hp : p.Prime := Fact.out
  have hPred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hPredND : ¬ p ∣ p - 1 :=
    fun hd => (Nat.not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos)) (Nat.le_of_dvd hPred hd)
  have hn : 0 < n := Nat.mul_pos he hPred
  have hpn : ¬ p ∣ n := hp.not_dvd_mul hpe hPredND
  have hnU : U ^ n = 1 := by
    change U ^ (e * (p - 1)) = 1
    rw [pow_mul, hU, one_pow]
  have hnV : V ^ n = 1 := by
    change V ^ (e * (p - 1)) = 1
    rw [pow_mul, hV, one_pow]
  have hm₂ : h₂ ^ (p - 1) = 1 := by
    dsimp only [h₂]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hm, one_pow]
  have hmβ (m : ℕ) : β m ^ (p - 1) = 1 := by
    change ((h₂⁻¹) ^ m) ^ (p - 1) = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow, hm₂, inv_one, one_pow]
  let un := (isUnit_padic_natCast p n hpn).unit
  have hden₀ : (n : ℤ_[p]) * (↑un⁻¹ : ℤ_[p]) = 1 := by
    rw [← (isUnit_padic_natCast p n hpn).unit_spec]
    exact Units.mul_inv un
  have hden₁ : (n : R[p, s]) * red (↑un⁻¹ : ℤ_[p]) = 1 := by
    rw [← map_natCast red, ← map_mul, hden₀, map_one]
  have hden : red (↑un⁻¹ : ℤ_[p]) = d :=
    (ZMod.inv_eq_of_mul_eq_one (p ^ s) _ _ hden₁).symm
  have hBrace (m : ℕ) (t : Δ) (z : B) (ht : t ^ n = 1) :
      curlyWord p (β m) (i (Multiplicative.ofAdd z)) (j t) =
        i (Multiplicative.ofAdd (A (β m) t z)) := by
    have hnβ : β m ^ n = 1 := by
      change β m ^ (e * (p - 1)) = 1
      rw [Nat.mul_comm, pow_mul, hmβ, one_pow]
    change curlyWord p (β m) (SemidirectProduct.inl (Multiplicative.ofAdd z) : E[ρ])
      (SemidirectProduct.inr t) = _
    rw [curlyWord_eq_weightedInertiaAverage p s ρ (β m) t z n hn hpn ht (hmβ m) hnβ]
    change i (Multiplicative.ofAdd
      (weightedInertiaAverage ρ (red (↑(β m) : ℤ_[p])) (t ^ 2) n (red (↑un⁻¹ : ℤ_[p])) z)) = _
    rw [hden]
  have hdyadic (g : Δ) : profinitePower (j g) π₂ = j (profinitePower g π₂) :=
    (map_profinitePower jₜ g π₂).symm
  have hConj (t : Δ) (z : B) :
      j t * i (Multiplicative.ofAdd z) * (j t)⁻¹ = i (Multiplicative.ofAdd (ρ t z)) := by
    rw [← map_inv j]
    exact (SemidirectProduct.inl_aut t (Multiplicative.ofAdd z)).symm
  change wildAuxiliary p h (j σ) (j τ) (i (Multiplicative.ofAdd x)) = i
    (Multiplicative.ofAdd (ρ U x + ρ V u + ρ (σ₂ * Z) v + ρ Z v))
  unfold wildAuxiliary
  simp only [hdyadic, ← map_pow j, ← map_mul j]
  change (j U * i (Multiplicative.ofAdd x) * (j U)⁻¹) *
      (j V * curlyWord p (β (p + 1)) (i (Multiplicative.ofAdd x)) (j U) * (j V)⁻¹) *
      (j (σ₂ * Z) *
        curlyWord p (β ((p - 1) / 2))
          (curlyWord p (β (p + 1)) (i (Multiplicative.ofAdd x)) (j U)) (j V) *
        (j (σ₂ * Z))⁻¹) *
      (j Z *
        curlyWord p (β ((p - 1) / 2))
          (curlyWord p (β (p + 1)) (i (Multiplicative.ofAdd x)) (j U)) (j V) * (j Z)⁻¹) = _
  rw [hBrace (p + 1) U x hnU, hBrace ((p - 1) / 2) V u hnV,
    hConj, hConj, hConj, hConj, ← map_mul i, ← map_mul i, ← map_mul i]
  rfl

/-- For an odd residue prime and a finite dyadic tame group, its cardinality is a common
prime-to-`p` period for the two averaging elements of the auxiliary word. -/
theorem exists_primeToPeriod_wildAuxiliary_of_twoGroup
    (hp : 2 < p) (hΔ : IsPGroup 2 Δ) (σ τ : Δ) :
    ∃ e : ℕ, 0 < e ∧ ¬ p ∣ e ∧
      ((profinitePower τ π₂) ^ (p + 1)) ^ e = 1 ∧
      (profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)) ^ e = 1 := by
  obtain ⟨k, hk⟩ := isPGroup_iff_card_dvd_pow.mp hΔ
  have hpe : ¬ p ∣ Nat.card Δ := by
    intro hd
    have hd₂ := (Fact.out : p.Prime).dvd_of_dvd_pow (hd.trans hk)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd₂)
  exact ⟨Nat.card Δ, Nat.card_pos, hpe, pow_card_eq_one', pow_card_eq_one'⟩


namespace FiniteExtensionModel

private theorem unit_pow_pred_of_dyadic (hp : 2 < p)
    (u : (R[p, s])ˣ) {k : ℕ} (hu : u ^ (2 ^ k) = 1) : u ^ (p - 1) = 1 := by
  cases s with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    apply Units.ext
    exact Subsingleton.elim _ _
  | succ s =>
    have hp' : p.Prime := Fact.out
    have hp₂ : p.Coprime 2 := hp'.coprime_iff_not_dvd.mpr (by
      intro hd
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd))
    have hOrder : orderOf u ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hu
    have hCoprime : (orderOf u).Coprime (p ^ s) :=
      ((hp₂.pow_right k).coprime_dvd_right hOrder).symm.pow_right s
    have hCard : orderOf u ∣ p ^ s * (p - 1) := by
      rw [← Nat.totient_prime_pow_succ hp' s, ← ZMod.card_units_eq_totient]
      exact orderOf_dvd_card
    exact orderOf_dvd_iff_pow_eq_one.mp (hCoprime.dvd_of_dvd_mul_left hCard)

/-- The original finite-extension auxiliary word, with its actual set-theoretic
inverse-character lifts on all tame elements, gives the four ordered translates
and the two cyclotomic averages. The common period is the order of the actual
dyadic tame subgroup times `p - 1`; no condition on the Frobenius character or
specialization of the two integer parameters is imposed. -/
theorem wildAuxiliary_eq_weightedInertiaAverages
    (hp : 2 < p) (f : ℕ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (χ : Δ →* (R[p, s])ˣ)
    (hβ : ∀ t, PadicInt.toZModPow s (β t : ℤ_[p]) = (↑((χ (q t))⁻¹) : R[p, s]))
    (x : B) :
    let σ := q (TamePresentation.sigma (p ^ f))
    let τ := q (TamePresentation.tau (p ^ f))
    let σ₂ := profinitePower σ π₂
    let τ₂ := profinitePower τ π₂
    let U := τ₂ ^ (p + 1)
    let V := σ₂ * τ₂ ^ a
    let W := σ₂ * τ₂ ^ b
    let Z := τ₂ ^ ((p + 1) / 2)
    let e := Nat.card (Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂ : Subgroup Δ)
    let N := e * (p - 1)
    let P (t : Δ) (z : B) :=
      weightedInertiaAverage ρ (↑((χ t)⁻¹) : R[p, s]) (t ^ 2) N (N : R[p, s])⁻¹ z
    wildAuxiliary p f β a b (SemidirectProduct.inr σ : E[ρ]) (SemidirectProduct.inr τ)
      (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (ρ U x + ρ V (P U x) + ρ W (P V (P U x)) + ρ Z (P V (P U x)))) := by
  intro σ τ σ₂ τ₂ U V W Z e N P
  let H : Subgroup Δ := Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂
  have ht : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change q (TamePresentation.sigma (p ^ f)) * q (TamePresentation.tau (p ^ f)) *
      (q (TamePresentation.sigma (p ^ f)))⁻¹ =
        q (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, TamePresentation.relation, map_pow]
  have hH : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ ht
  have he : 0 < e := Nat.card_pos
  have hpe : ¬ p ∣ e := by
    obtain ⟨k, hk⟩ := isPGroup_iff_card_dvd_pow.mp hH
    intro hd
    have hd₂ := (Fact.out : p.Prime).dvd_of_dvd_pow (hd.trans hk)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd₂)
  have hPred : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hpPred : ¬ p ∣ p - 1 := fun hd =>
    (Nat.not_le_of_gt (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos))
      (Nat.le_of_dvd hPred hd)
  have hN : 0 < N := Nat.mul_pos he hPred
  have hpN : ¬ p ∣ N := (Fact.out : p.Prime).not_dvd_mul hpe hpPred
  have hPeriod (t : Δ) (ht : t ∈ H) : t ^ N = 1 := by
    have heT : t ^ e = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨t, ht⟩ : H)))
    change t ^ (e * (p - 1)) = 1
    rw [pow_mul, heT, one_pow]
  have hCharacter (t : Δ) (ht : t ∈ H) : χ t ^ (p - 1) = 1 := by
    obtain ⟨k, hk⟩ := hH ⟨t, ht⟩
    apply unit_pow_pred_of_dyadic p s hp (χ t) (k := k)
    rw [← map_pow, show t ^ (2 ^ k) = 1 from congrArg Subtype.val hk, map_one]
  have hInverse (t : Δ) (m : ℕ) (hm : χ t ^ m = 1) :
      (↑((χ t)⁻¹) : R[p, s]) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hm, inv_one, Units.val_one]
  have hStream (t : TamePresentation.Carrier (p ^ f)) (j : ℕ) :
      PadicInt.toZModPow s (β (t ^ j) : ℤ_[p]) =
        (↑((χ (q t))⁻¹) : R[p, s]) ^ j := by
    rw [hβ, map_pow, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  let red : ℤ_[p] →+* R[p, s] := PadicInt.toZModPow s
  let un := (isUnit_padic_natCast p N hpN).unit
  have hden₀ : (N : ℤ_[p]) * (↑un⁻¹ : ℤ_[p]) = 1 := by
    rw [← (isUnit_padic_natCast p N hpN).unit_spec]
    exact Units.mul_inv un
  have hden₁ : (N : R[p, s]) * red (↑un⁻¹ : ℤ_[p]) = 1 := by
    rw [← map_natCast red, ← map_mul, hden₀, map_one]
  have hden : red (↑un⁻¹ : ℤ_[p]) = (N : R[p, s])⁻¹ :=
    (ZMod.inv_eq_of_mul_eq_one (p ^ s) _ _ hden₁).symm
  let i : Multiplicative B →* E[ρ] := SemidirectProduct.inl
  let j : Δ →* E[ρ] := SemidirectProduct.inr
  let jₜ : Δ →ₜ* E[ρ] := ⟨j, continuous_of_discreteTopology⟩
  have hBrace (t : TamePresentation.Carrier (p ^ f)) (z : B) (ht : q t ∈ H) :
      normalizedWord p (fun m => (β (t ^ m) : ℤ_[p]))
        (i (Multiplicative.ofAdd z)) (j (q t)) 2 =
          i (Multiplicative.ofAdd (P (q t) z)) := by
    have hχN : χ (q t) ^ N = 1 := by
      rw [← map_pow, hPeriod (q t) ht, map_one]
    rw [normalizedWord_eq_weightedInertiaAverage p s ρ
      (fun m => (β (t ^ m) : ℤ_[p])) (q t) z 2 (↑((χ (q t))⁻¹) : R[p, s])
      (hStream t) N hN hpN (hPeriod (q t) ht)
      (hInverse (q t) (p - 1) (hCharacter (q t) ht)) (hInverse (q t) N hχN)]
    change i (Multiplicative.ofAdd
      (weightedInertiaAverage ρ (↑((χ (q t))⁻¹) : R[p, s]) ((q t) ^ 2) N
        (red (↑un⁻¹ : ℤ_[p])) z)) = _
    rw [hden]
  let σT := profinitePower (TamePresentation.sigma (p ^ f)) π₂
  let τT := profinitePower (TamePresentation.tau (p ^ f)) π₂
  have hqσ₂ : q σT = σ₂ := map_profinitePower q _ _
  have hqτ₂ : q τT = τ₂ := map_profinitePower q _ _
  have hqU : q (τT ^ (p + 1)) = U := by rw [map_pow, hqτ₂]
  have hqV : q (σT * τT ^ a) = V := by rw [map_mul, map_zpow, hqσ₂, hqτ₂]
  have hIH : Subgroup.zpowers τ₂ ≤ H := le_sup_left
  have hSH : Subgroup.zpowers σ₂ ≤ H := le_sup_right
  have hU : U ∈ H := hIH (Subgroup.npow_mem_zpowers τ₂ (p + 1))
  have hV : V ∈ H := H.mul_mem (hSH (Subgroup.mem_zpowers σ₂))
    (hIH (Subgroup.zpow_mem_zpowers τ₂ a))
  have hBraceU (z : B) :
      normalizedWord p (fun m => (β ((τT ^ (p + 1)) ^ m) : ℤ_[p]))
        (i (Multiplicative.ofAdd z)) (j U) 2 = i (Multiplicative.ofAdd (P U z)) := by
    have hmem : q (τT ^ (p + 1)) ∈ H := by rw [hqU]; exact hU
    simpa only [hqU] using hBrace (τT ^ (p + 1)) z hmem
  have hBraceV (z : B) :
      normalizedWord p (fun m => (β ((σT * τT ^ a) ^ m) : ℤ_[p]))
        (i (Multiplicative.ofAdd z)) (j V) 2 = i (Multiplicative.ofAdd (P V z)) := by
    have hmem : q (σT * τT ^ a) ∈ H := by rw [hqV]; exact hV
    simpa only [hqV] using hBrace (σT * τT ^ a) z hmem
  have hdyadic (t : Δ) : profinitePower (j t) π₂ = j (profinitePower t π₂) :=
    (map_profinitePower jₜ t π₂).symm
  have hConj (t : Δ) (z : B) :
      j t * i (Multiplicative.ofAdd z) * (j t)⁻¹ = i (Multiplicative.ofAdd (ρ t z)) := by
    rw [← map_inv j]
    exact (SemidirectProduct.inl_aut t (Multiplicative.ofAdd z)).symm
  change wildAuxiliary p f β a b (j σ) (j τ) (i (Multiplicative.ofAdd x)) = _
  unfold wildAuxiliary
  simp only [hdyadic, ← map_pow j, ← map_zpow j, ← map_mul j]
  change (j U * i (Multiplicative.ofAdd x) * (j U)⁻¹) *
      (j V * normalizedWord p (fun m => (β ((τT ^ (p + 1)) ^ m) : ℤ_[p]))
        (i (Multiplicative.ofAdd x)) (j U) 2 * (j V)⁻¹) *
      (j W * normalizedWord p (fun m => (β ((σT * τT ^ a) ^ m) : ℤ_[p]))
        (normalizedWord p (fun m => (β ((τT ^ (p + 1)) ^ m) : ℤ_[p]))
          (i (Multiplicative.ofAdd x)) (j U) 2) (j V) 2 * (j W)⁻¹) *
      (j Z * normalizedWord p (fun m => (β ((σT * τT ^ a) ^ m) : ℤ_[p]))
        (normalizedWord p (fun m => (β ((τT ^ (p + 1)) ^ m) : ℤ_[p]))
          (i (Multiplicative.ofAdd x)) (j U) 2) (j V) 2 * (j Z)⁻¹) = _
  rw [hBraceU, hBraceV, hConj, hConj, hConj, hConj,
    ← map_mul i, ← map_mul i, ← map_mul i]
  rfl

end FiniteExtensionModel

end JannsenWingberg
