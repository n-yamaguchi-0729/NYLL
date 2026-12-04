/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCohomology
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryTame
public import Nyll.JannsenWingberg.Presentation.Relators
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModel
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame

/-!
# The normalized relator in finite semidirect products

The profinite powers of §5 in the attached manuscript reduce to an ordinary
weighted inertia average on the actual finite coefficient subgroup.
-/

@[expose] public section

namespace JannsenWingberg

open scoped BigOperators commutatorElement

open ClassFormation

variable (p s : ℕ) [Fact p.Prime]

/-- Reduction of a `p`-supported profinite exponent modulo `p^s` reads its
`p`-adic coordinate followed by the ordinary coefficient reduction. -/
theorem zHatReduction_primeExponent_prime_pow (a : ℤ_[p]) :
    zHatReduction (p ^ s) (pow_pos (Fact.out : p.Prime).pos s)
      (primeExponent ⟨p, Fact.out⟩ a) = PadicInt.toZModPow s a := by
  classical
  let q : Nat.Primes := ⟨p, Fact.out⟩
  have hCoordinate : zHatToPadicInt q (primeExponent q a) = a := by
    unfold primeExponent
    rw [← zHatToProfiniteIntegerPrimeProduct_apply,
      ← zHatRingEquivProfiniteIntegerPrimeProduct_apply,
      RingEquiv.apply_symm_apply, dite_eq_left rfl]
  calc
    _ = ((PadicInt.toZModPow s).comp (zHatToPadicInt q)) (primeExponent q a) :=
      (DFunLike.congr_fun (toZModPow_zHatToPadicInt q s) (primeExponent q a)).symm
    _ = PadicInt.toZModPow s a := by rw [RingHom.comp_apply, hCoordinate]

variable {B Δ : Type*} [AddCommGroup B] [Module (ZMod (p ^ s)) B] [Group Δ]
variable (ρ : Δ →* B ≃ₗ[ZMod (p ^ s)] B)

local notation "E[" act "]" => SemidirectProduct _ _ (multiplicativeLinearAction act)

variable [TopologicalSpace E[ρ]] [Finite E[ρ]] [DiscreteTopology E[ρ]]

private theorem profinitePower_inl_primeExponent (a : B) (z : ℤ_[p]) :
    profinitePower (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (primeExponent ⟨p, Fact.out⟩ z) =
      SemidirectProduct.inl (Multiplicative.ofAdd (PadicInt.toZModPow s z • a)) := by
  have hQ : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  have hne : NeZero (p ^ s) := ⟨hQ.ne'⟩
  have hpower : (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ]) ^ (p ^ s) = 1 := by
    simp only [← map_pow, ← ofAdd_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) (p ^ s), ZMod.natCast_self, zero_smul,
      ofAdd_zero, map_one]
  rw [profinitePower_eq_pow_reduction _ hQ hpower, zHatReduction_primeExponent_prime_pow,
    ← map_pow, ← ofAdd_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)), ZMod.natCast_zmod_val]


private theorem inverse_mul_natCast_eq_one (m : ℕ) (h : IsUnit (m : ℤ_[p])) :
    (↑h.unit⁻¹ : ℤ_[p]) * (m : ℤ_[p]) = 1 :=
  (congrArg ((↑h.unit⁻¹ : ℤ_[p]) * ·) h.unit_spec.symm).trans (Units.inv_mul h.unit)

variable [TopologicalSpace Δ] [Finite Δ] [DiscreteTopology Δ]

private theorem finiteInertiaWord_profinitePower_eq_average
    (τ : Δ) (a : B) (b : ZMod (p ^ s)) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (hτ : τ ^ e = 1) (hbm : b ^ (p - 1) = 1)
    (hbe : b ^ e = 1) :
    profinitePower (finiteInertiaWord ρ b τ a (p - 1)) (normExponent p) =
      SemidirectProduct.inl (Multiplicative.ofAdd (weightedInertiaAverage ρ b τ e
        (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) a)) := by
  let w : E[ρ] := finiteInertiaWord ρ b τ a (p - 1)
  let n : E[ρ] := profinitePower w (normExponent p)
  let S : B := ∑ j ∈ Finset.range e, b ^ j • ρ (τ ^ j) a
  let f : E[ρ] →ₜ* Δ :=
    ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hw : f w = τ ^ (p - 1) := by
    change (finiteInertiaWord ρ b τ a (p - 1)).right = _
    rw [finiteInertiaWord_eq]
  have hRight : n.right = 1 := by
    change f (profinitePower w (normExponent p)) = 1
    rw [map_profinitePower, hw, normExponent]
    have hpower : (τ ^ (p - 1)) ^ e = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hτ, one_pow]
    exact profinitePower_eq_one_of_reduction_eq_zero _ he hpower
      (zHatReduction_primeExponent_eq_zero ⟨p, Fact.out⟩ he hpe _)
  have hPower : n ^ e = (SemidirectProduct.inl (Multiplicative.ofAdd S) : E[ρ]) := by
    change (profinitePower _ _) ^ e = _
    rw [← profinitePower_pow, finiteInertiaWord_pow_eq_weighted_sum ρ b τ a (p - 1) e
      hbm hbe hτ, normExponent, profinitePower_inl_primeExponent]
    apply congrArg SemidirectProduct.inl
    apply congrArg Multiplicative.ofAdd
    change PadicInt.toZModPow (p := p) s (↑((isUnit_padic_pred p).unit⁻¹)) •
      ((p - 1) • S) = S
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) (p - 1), smul_smul,
      ← map_natCast (PadicInt.toZModPow (p := p) s), ← map_mul,
      inverse_mul_natCast_eq_one p (p - 1) (isUnit_padic_pred p), map_one, one_smul]
  have hInl : n = (SemidirectProduct.inl n.left : E[ρ]) := SemidirectProduct.ext rfl hRight
  have hLeft : e • n.left.toAdd = S := by
    have h := congrArg (fun x : E[ρ] => x.left.toAdd) hPower
    rw [hInl, ← map_pow] at h
    exact h
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    change n.left.toAdd =
      PadicInt.toZModPow (p := p) s (↑((isUnit_padic_natCast p e hpe).unit⁻¹)) • S
    rw [← hLeft, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) e, smul_smul,
      ← map_natCast (PadicInt.toZModPow (p := p) s), ← map_mul,
      inverse_mul_natCast_eq_one p e (isUnit_padic_natCast p e hpe), map_one, one_smul]
  · exact hRight

/-- The actual normalized angle word in a finite semidirect product is the
cyclotomic-weighted inertia average. -/
theorem angleWord_eq_weightedInertiaAverage
    (h : ℤ_[p]ˣ) (τ : Δ) (a : B) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (hτ : τ ^ e = 1) (hm : h ^ (p - 1) = 1)
    (hχ : h ^ e = 1) :
    angleWord p h (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (SemidirectProduct.inr τ) =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (weightedInertiaAverage ρ (PadicInt.toZModPow s (↑(h⁻¹) : ℤ_[p])) τ e
            (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) a)) := by
  let b : ZMod (p ^ s) := PadicInt.toZModPow s (↑(h⁻¹) : ℤ_[p])
  have hPow {k : ℕ} (hk : h ^ k = 1) : b ^ k = 1 := by
    have hi : h⁻¹ ^ k = 1 := by rw [inv_pow, hk, inv_one]
    change (PadicInt.toZModPow s (↑(h⁻¹) : ℤ_[p])) ^ k = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hi, Units.val_one, map_one]
  change profinitePower (((List.range (p - 1)).map fun j =>
    profinitePower (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (primeExponent ⟨p, Fact.out⟩ ((↑(h⁻¹) : ℤ_[p]) ^ j)) *
        SemidirectProduct.inr τ).prod) (normExponent p) = _
  simp only [profinitePower_inl_primeExponent, map_pow, ← SemidirectProduct.mk_eq_inl_mul_inr]
  change profinitePower (finiteInertiaWord ρ b τ a (p - 1)) (normExponent p) = _
  exact finiteInertiaWord_profinitePower_eq_average p s ρ τ a b e he hpe hτ
    (hPow hm) (hPow hχ)

/-- The normalized curly word averages the powers of `ρ₀²`, with the inverse
cyclotomic coefficient prescribed by the formula. -/
theorem curlyWord_eq_weightedInertiaAverage
    (h : ℤ_[p]ˣ) (ρ₀ : Δ) (a : B) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (hρ : ρ₀ ^ e = 1) (hm : h ^ (p - 1) = 1)
    (hχ : h ^ e = 1) :
    curlyWord p h (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (SemidirectProduct.inr ρ₀) =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (weightedInertiaAverage ρ (PadicInt.toZModPow s (↑h : ℤ_[p])) (ρ₀ ^ 2) e
            (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) a)) := by
  let b : ZMod (p ^ s) := PadicInt.toZModPow s (↑h : ℤ_[p])
  have hPow {k : ℕ} (hk : h ^ k = 1) : b ^ k = 1 := by
    change (PadicInt.toZModPow s (↑h : ℤ_[p])) ^ k = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hk, Units.val_one, map_one]
  have hρ₂ : (ρ₀ ^ 2) ^ e = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hρ, one_pow]
  change profinitePower (((List.range (p - 1)).map fun j =>
    profinitePower (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (primeExponent ⟨p, Fact.out⟩ ((↑h : ℤ_[p]) ^ j)) *
        (SemidirectProduct.inr ρ₀ : E[ρ]) ^ 2).prod) (normExponent p) = _
  simp only [profinitePower_inl_primeExponent, (PadicInt.toZModPow s).map_pow,
    ← map_pow SemidirectProduct.inr, ← SemidirectProduct.mk_eq_inl_mul_inr]
  change profinitePower (finiteInertiaWord ρ b (ρ₀ ^ 2) a (p - 1)) (normExponent p) = _
  exact finiteInertiaWord_profinitePower_eq_average p s ρ (ρ₀ ^ 2) a b e he hpe hρ₂
    (hPow hm) (hPow hχ)

namespace FiniteExtensionModel

/-- The original full auxiliary word is trivial when its wild generator is
trivial in a finite tame target. The same dyadic calculation applies to every
lift function and both original integer exponents. -/
theorem wildAuxiliary_one_of_tame_relation
    (hp : 2 < p) (f : ℕ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (σ τ : Δ) (ht : σ * τ * σ⁻¹ = τ ^ (p ^ f)) :
    wildAuxiliary p f β a b σ τ 1 = 1 := by
  let π₂ := primeIdempotent ⟨2, Nat.prime_two⟩
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let I := Subgroup.zpowers τ₂
  let S := Subgroup.zpowers σ₂
  let H := I ⊔ S
  have hH : IsPGroup 2 H := dyadicTameSubgroup_isPGroup σ τ ht
  have hNorm (v : Δ) (hv : v ∈ H) (c : ℕ → ℤ_[p]) :
      normalizedWord p c 1 v 2 = 1 := by
    obtain ⟨k, hk⟩ := hH ⟨v, hv⟩
    have hpow : v ^ (2 ^ k) = 1 := congrArg Subtype.val hk
    have hpk : ¬ p ∣ 2 ^ k := by
      intro hd
      have hd₂ := (Fact.out : p.Prime).dvd_of_dvd_pow hd
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd₂)
    have hpos : 0 < 2 ^ k := pow_pos (by decide) k
    have hnorm : profinitePower v (normExponent p) = 1 :=
      profinitePower_eq_one_of_reduction_eq_zero v hpos hpow
        (zHatReduction_primeExponent_eq_zero ⟨p, Fact.out⟩ hpos hpk _)
    simp only [normalizedWord_one, hnorm, one_pow]
  have hIH : I ≤ H := le_sup_left
  have hSH : S ≤ H := le_sup_right
  have hρ : τ₂ ^ (p + 1) ∈ H := hIH (Subgroup.npow_mem_zpowers _ _)
  have hu : σ₂ * τ₂ ^ a ∈ H :=
    H.mul_mem (hSH (Subgroup.mem_zpowers σ₂)) (hIH (Subgroup.zpow_mem_zpowers τ₂ a))
  dsimp only [σ₂, τ₂, π₂] at hρ hu
  unfold wildAuxiliary
  change _ = (1 : Δ)
  simp only [hNorm _ hρ, hNorm _ hu, mul_one, mul_inv_cancel]

/-- The actual normalized word depends only on the reductions of its chosen
exponents. In particular, the set-theoretic lift stream `b j = β(t^j)` gives
the same weighted average when those reductions are `c^j`. The cases `k = 1`
and `k = 2` retain the distinct tame powers in the two manuscript words. -/
theorem normalizedWord_eq_weightedInertiaAverage
    (b : ℕ → ℤ_[p]) (τ : Δ) (a : B) (k : ℕ) (c : ZMod (p ^ s))
    (hb : ∀ j, PadicInt.toZModPow s (b j) = c ^ j)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e) (hτ : τ ^ e = 1)
    (hcm : c ^ (p - 1) = 1) (hce : c ^ e = 1) :
    normalizedWord p b (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (SemidirectProduct.inr τ) k =
      SemidirectProduct.inl
        (Multiplicative.ofAdd
          (weightedInertiaAverage ρ c (τ ^ k) e
            (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) a)) := by
  have hτk : (τ ^ k) ^ e = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hτ, one_pow]
  change profinitePower (((List.range (p - 1)).map fun j =>
    profinitePower (SemidirectProduct.inl (Multiplicative.ofAdd a) : E[ρ])
      (primeExponent ⟨p, Fact.out⟩ (b j)) *
        (SemidirectProduct.inr τ : E[ρ]) ^ k).prod) (normExponent p) = _
  simp only [profinitePower_inl_primeExponent, hb, ← map_pow SemidirectProduct.inr,
    ← SemidirectProduct.mk_eq_inl_mul_inr]
  change profinitePower (finiteInertiaWord ρ c (τ ^ k) a (p - 1)) (normExponent p) = _
  exact finiteInertiaWord_profinitePower_eq_average p s ρ (τ ^ k) a c e he hpe hτk hcm hce

private theorem commutatorProduct_inl_wildAuxiliary_eq_one
    (hp : 2 < p) (f n : ℕ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (σ τ : Δ) (ht : σ * τ * σ⁻¹ = τ ^ (p ^ f)) (x : ℕ → B) :
    commutatorProduct n (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i)))
      (wildAuxiliary p f β a b (SemidirectProduct.inr σ : E[ρ])
        (SemidirectProduct.inr τ) (SemidirectProduct.inl (Multiplicative.ofAdd (x 1)))) = 1 := by
  let y : E[ρ] := wildAuxiliary p f β a b (SemidirectProduct.inr σ)
    (SemidirectProduct.inr τ) (SemidirectProduct.inl (Multiplicative.ofAdd (x 1)))
  let π : E[ρ] →ₜ* Δ := ⟨SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  have hy : y = SemidirectProduct.inl y.left := by
    apply SemidirectProduct.ext
    · rfl
    · change π (wildAuxiliary p f β a b (SemidirectProduct.inr σ)
        (SemidirectProduct.inr τ) (SemidirectProduct.inl (Multiplicative.ofAdd (x 1)))) = 1
      rw [map_wildAuxiliary]
      exact wildAuxiliary_one_of_tame_relation p hp f β a b σ τ ht
  have hComm (u v : Multiplicative B) :
      commutatorWord (SemidirectProduct.inl u : E[ρ]) (SemidirectProduct.inl v) = 1 := by
    change ⁅(SemidirectProduct.inl u : E[ρ]), SemidirectProduct.inl v⁆ = 1
    exact commutatorElement_eq_one_iff_commute.mpr ((Commute.all u v).map SemidirectProduct.inl)
  change commutatorProduct n
    (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i)) : ℕ → E[ρ]) y = 1
  rw [hy]
  unfold commutatorProduct
  split_ifs <;> simp only [hComm, List.map_const', List.prod_replicate, one_pow, mul_one]

/-- In any finite target with abelian wild part, the complete displayed
relator has the weighted-average-minus-Frobenius coordinate and the actual depth power.
Every wild profile is retained. The odd auxiliary is proved to lie in the
abelian wild subgroup, so this formula covers both parities and arbitrary
integer choices `a` and `b`. -/
theorem wildRelator_eq_inl_weightedInertiaAverage
    (hp : 2 < p) (f n d : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (σ τ : Δ) (ht : σ * τ * σ⁻¹ = τ ^ (p ^ f)) (x : ℕ → B)
    (c : ZMod (p ^ s))
    (hβ : ∀ j, PadicInt.toZModPow s
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) = c ^ j)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e) (hτ : τ ^ e = 1)
    (hcm : c ^ (p - 1) = 1) (hce : c ^ e = 1) :
    wildRelator p f n d g β a b (SemidirectProduct.inr σ : E[ρ])
      (SemidirectProduct.inr τ)
      (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i))) =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (PadicInt.toZModPow s (g : ℤ_[p]) •
            weightedInertiaAverage ρ c τ e
              (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) (x 0) -
          ρ σ (x 0) + (p ^ d) • x 1)) := by
  let y : E[ρ] := wildAuxiliary p f β a b (SemidirectProduct.inr σ)
    (SemidirectProduct.inr τ) (SemidirectProduct.inl (Multiplicative.ofAdd (x 1)))
  have hProduct : commutatorProduct n
      (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i)) : ℕ → E[ρ]) y = 1 :=
    commutatorProduct_inl_wildAuxiliary_eq_one p s ρ hp f n β a b σ τ ht x
  have hConj : (SemidirectProduct.inr σ : E[ρ]) *
      SemidirectProduct.inl (Multiplicative.ofAdd (x 0)) * (SemidirectProduct.inr σ)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (ρ σ (x 0))) := by
    rw [← map_inv]
    exact (SemidirectProduct.inl_aut σ (Multiplicative.ofAdd (x 0))).symm
  have hNorm : normalizedWord p
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]))
      (SemidirectProduct.inl (Multiplicative.ofAdd (x 0)) : E[ρ])
      (SemidirectProduct.inr τ) 1 =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (weightedInertiaAverage ρ c τ e
          (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) (x 0))) := by
    simpa only [pow_one] using normalizedWord_eq_weightedInertiaAverage p s ρ
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) τ (x 0) 1 c hβ
      e he hpe hτ hcm hce
  have hPow : (SemidirectProduct.inl (Multiplicative.ofAdd (x 1)) : E[ρ]) ^ (p ^ d) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((p ^ d) • x 1)) := by
    rw [← map_pow, ← ofAdd_nsmul]
  change ((SemidirectProduct.inr σ : E[ρ]) *
      SemidirectProduct.inl (Multiplicative.ofAdd (x 0)) * (SemidirectProduct.inr σ)⁻¹)⁻¹ *
    (padicPower p
      (normalizedWord p (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]))
        (SemidirectProduct.inl (Multiplicative.ofAdd (x 0))) (SemidirectProduct.inr τ) 1)
      (g : ℤ_[p]) * (SemidirectProduct.inl (Multiplicative.ofAdd (x 1))) ^ (p ^ d) *
      commutatorProduct n (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i))) y) = _
  rw [hConj, hNorm, padicPower, profinitePower_inl_primeExponent, hPow, hProduct, mul_one,
    ← map_inv, ← map_mul, ← map_mul]
  apply congrArg SemidirectProduct.inl
  apply Multiplicative.toAdd.injective
  change -(ρ σ (x 0)) +
      (PadicInt.toZModPow s (g : ℤ_[p]) •
        weightedInertiaAverage ρ c τ e
          (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) (x 0) +
        (p ^ d) • x 1) =
      PadicInt.toZModPow s (g : ℤ_[p]) •
          weightedInertiaAverage ρ c τ e
            (PadicInt.toZModPow s ((isUnit_padic_natCast p e hpe).unit⁻¹ : ℤ_[p]ˣ)) (x 0) -
        ρ σ (x 0) + (p ^ d) • x 1
  abel

/-- Killing the scalar wild profile makes the full relation equal to its
original depth power on the first regular generator. This holds at every
coefficient depth and uses the actual lift function without any higher-depth
congruence assumption on it. -/
theorem wildRelator_eq_inl_power_of_scalar_zero
    (hp : 2 < p) (f n d : ℕ) (hf : 0 < f) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (x : ℕ → B) (hx₀ : x 0 = 0) :
    wildRelator p f n d g β a b
      (SemidirectProduct.inr (q (TamePresentation.sigma (p ^ f))) : E[ρ])
      (SemidirectProduct.inr (q (TamePresentation.tau (p ^ f))))
      (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i))) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((p ^ d) • x 1)) := by
  let σ := q (TamePresentation.sigma (p ^ f))
  let τ := q (TamePresentation.tau (p ^ f))
  have ht : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change q (TamePresentation.sigma (p ^ f)) * q (TamePresentation.tau (p ^ f)) *
      (q (TamePresentation.sigma (p ^ f)))⁻¹ = q (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  let t : Δ →ₜ* E[ρ] := ⟨SemidirectProduct.inr, continuous_of_discreteTopology⟩
  let φ := t.comp q
  have hNorm : normalizedWord p
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]))
      (1 : E[ρ]) (SemidirectProduct.inr τ) 1 = 1 := by
    have hnorm := congrArg φ (normalizedWord_one_tame p f hf
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) 1)
    rw [map_normalizedWord, map_one] at hnorm
    exact hnorm
  have hProduct :=
    commutatorProduct_inl_wildAuxiliary_eq_one p s ρ hp f n β a b σ τ ht x
  change wildRelator p f n d g β a b (SemidirectProduct.inr σ : E[ρ])
    (SemidirectProduct.inr τ) (fun i => SemidirectProduct.inl (Multiplicative.ofAdd (x i))) = _
  simp only [wildRelator, hx₀, ofAdd_zero, map_one, mul_one, mul_inv_cancel,
    inv_one, hNorm, padicPower, one_profinitePower, one_mul]
  rw [hProduct, mul_one, ← map_pow, ← ofAdd_nsmul]

end FiniteExtensionModel

end JannsenWingberg
