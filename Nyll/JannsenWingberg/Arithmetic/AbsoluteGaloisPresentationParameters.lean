/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.FiniteRealization
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTameComparison
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
public import Nyll.JannsenWingberg.Tame.Teichmuller
public import Mathlib.Algebra.Group.Even

/-! # Choosing the marked presentation from a finite extension of the p-adics -/

public section

namespace JannsenWingberg.Arithmetic

open SchemeTheory EtaleFundamentalGroups.Inertia LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField.Examples.Qp CyclotomicMarking
open scoped ValuativeRel

/-- A finite tame cyclotomic character supplies its Frobenius unit, its inverse
lift on all tame elements, and the two square-class exponents at odd degree. -/
theorem exists_tamePresentationParameters (p f depth n : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hf : 0 < f) (hs : 0 < depth)
    (χ : TamePresentation.Carrier (p ^ f) →ₜ* (ZMod (p ^ depth))ˣ) :
    let res := ZMod.unitsMap (dvd_pow_self p hs.ne')
    let η := res.comp χ.toMonoidHom⁻¹
    let σ := TamePresentation.sigma (p ^ f)
    let τ := TamePresentation.tau (p ^ f)
    (n % 2 ≠ 0 → ¬ IsSquare (res (χ τ) : ZMod p)) →
    ∃ (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ),
      (χ σ : ZMod (p ^ depth)) = PadicInt.toZModPow depth (g : ℤ_[p]) ∧
      (∀ t, PadicInt.toZModPow depth (β t : ℤ_[p]) = (↑((χ t)⁻¹) : ZMod (p ^ depth))) ∧
      β σ = g⁻¹ ∧
      (∀ j : ℤ, β (τ ^ j) = teichmullerUnits p (res (χ τ)) ^ (-j)) ∧
      (n % 2 ≠ 0 → IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
        ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p))) := by
  intro res η σ τ hτ
  let red := Units.map (PadicInt.toZModPow (p := p) depth).toMonoidHom
  have : Fact (1 < p ^ depth) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hs.ne'⟩
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) depth) :=
    ZMod.ringHom_surjective _
  have hred : Function.Surjective red :=
    IsLocalRing.surjective_units_map_of_local_ringHom
      (PadicInt.toZModPow depth) hsurj (IsLocalHom.of_surjective _ hsurj)
  obtain ⟨g, hg⟩ := hred (χ σ)
  obtain ⟨β, hβ, hσ, hpow⟩ := exists_marked_inverse_character_lift p depth (p ^ f) hs
    χ.toMonoidHom (tame_character_inertia_pow_pred_eq_one p f depth hf hs χ.toMonoidHom) g hg
  have hexponents : ∃ a b : ℤ, n % 2 ≠ 0 → IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p)) := by
    by_cases hn : n % 2 ≠ 0
    · have hη : ¬ IsSquare (η τ : ZMod p) := by
        intro hsq
        have hu := Units.isSquare_coe_iff.mp hsq
        change IsSquare (res ((χ τ)⁻¹)) at hu
        rw [map_inv, isSquare_inv] at hu
        exact hτ hn (Units.isSquare_coe_iff.mpr hu)
      obtain ⟨a, b, hab⟩ := exists_exponents_square_nonsquare p (ne_of_gt hp) η σ τ hη
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  obtain ⟨a, b, hab⟩ := hexponents
  exact ⟨g, β, a, b, (congrArg Units.val hg).symm, fun t => congrArg Units.val (hβ t),
    hσ, hpow, hab⟩

/-- The depth is the last cyclotomic layer fixed by wild inertia. The action on that
layer gives the Frobenius unit, the inverse character lift and the square-class exponents. -/
structure IsPadicPresentationParameterChoice (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Algebra ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal]
    [IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier]
    (depth : ℕ) {f : ℕ} (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (eT : TamePresentation.Carrier (p ^ f) ≃ₜ*
      LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q) : Prop where
  /-- Wild inertia fixes all roots through the displayed depth. -/
  fixed : ∀ i ≤ depth, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ i) →
    ∀ u ∈ LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q, u ζ = ζ
  /-- Some wild element moves a primitive root at the next layer. -/
  moved : ∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (depth + 1)) ∧
    ∃ u ∈ LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q, u ζ ≠ ζ
  /-- The marked tame character records the action on a primitive root. The lifts and
  the odd-degree square classes use this same character. -/
  character : ∃ (ζ : SeparableClosure K) (hRoot : IsPrimitiveRoot ζ (p ^ depth))
      (χ : TamePresentation.Carrier (p ^ f) →ₜ* (ZMod (p ^ depth))ˣ) (hs : 0 < depth),
    let π := LocalTame.projection 𝒪[K] K (SeparableClosure K) Q
    let σ := TamePresentation.sigma (p ^ f)
    let τ := TamePresentation.tau (p ^ f)
    let res := ZMod.unitsMap (dvd_pow_self p hs.ne')
    let η := res.comp χ.toMonoidHom⁻¹
    (∀ u : Gal(SeparableClosure K/K), χ (eT.symm (π u)) = hRoot.autToPow K u) ∧
    (χ σ : ZMod (p ^ depth)) = PadicInt.toZModPow depth (g : ℤ_[p]) ∧
    (∀ t, PadicInt.toZModPow depth (β t : ℤ_[p]) = (↑((χ t)⁻¹) : ZMod (p ^ depth))) ∧
    β σ = g⁻¹ ∧
    (∀ j : ℤ, β (τ ^ j) = teichmullerUnits p (res (χ τ)) ^ (-j)) ∧
    (Module.finrank ℚ_[p] K % 2 ≠ 0 → IsSquare (-(η (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η (σ * τ ^ b) : ZMod p)))

/-- For a finite extension of the odd p-adics, the field supplies all the
parameters of its full absolute Galois presentation. The tame equivalence
carries the two displayed generators to the marked Frobenius and inertia. -/
theorem exists_padicFiniteExtension_markedEquiv_with_parameters (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (hp : 2 < p) (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [hQ : Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite _
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let n := Module.finrank ℚ_[p] K
    ∃ depth : ℕ, 0 < depth ∧
      ∃ (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
        (eT : TamePresentation.Carrier (p ^ f) ≃ₜ*
          LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q),
        eT (TamePresentation.sigma (p ^ f)) =
          LocalTame.markedFrobenius 𝒪[K] K (SeparableClosure K) Q ∧
        eT (TamePresentation.tau (p ^ f)) =
          LocalTame.markedInertia 𝒪[K] K (SeparableClosure K) Q ∧
        (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) ∧
        IsPadicPresentationParameterChoice p K Q depth g β a b eT ∧
        ∃ e : Gal(SeparableClosure K/K) ≃ₜ* FiniteExtensionModel.Carrier p f n depth g β a b,
          (FiniteExtensionModel.tameProjection p f n depth g β a b
            (padicFiniteExtension_degree_formula p K).2.1).comp
              (ContinuousMonoidHom.toContinuousMonoidHom e) =
            (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
              (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q) := by
  intro instLocal instResidue f n
  have hTame : ∃ eT : TamePresentation.Carrier (p ^ f) ≃ₜ*
      LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q,
      eT (TamePresentation.sigma (p ^ f)) =
        LocalTame.markedFrobenius 𝒪[K] K (SeparableClosure K) Q ∧
      eT (TamePresentation.tau (p ^ f)) =
        LocalTame.markedInertia 𝒪[K] K (SeparableClosure K) Q ∧
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q).comp
        (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) :=
    @exists_padicFiniteExtensionMarkedTameEquiv p _ K _ _ _ _ _ _ _
      (SeparableClosure K) _ _ _ Q hQ
  obtain ⟨eT, hFrob, hInertia, hDegree⟩ := hTame
  obtain ⟨depth, hs, hFixed, hMoved, ζ, _, _, _, hRoot, χRaw, hRaw⟩ :=
    exists_actualPadicFiniteExtensionWild_tameCharacter_orientation p hp K Q
  let χ := χRaw.comp (ContinuousMonoidHom.toContinuousMonoidHom eT)
  let res := ZMod.unitsMap (dvd_pow_self p hs.ne')
  let π := LocalTame.projection 𝒪[K] K (SeparableClosure K) Q
  let πAr := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp π
  have hAction (u : Gal(SeparableClosure K/K)) :
      χ (πAr u) = hRoot.autToPow K u := by
    change χRaw (eT (eT.symm (π u))) = _
    rw [eT.apply_symm_apply]
    exact hRaw u
  let ζp := (ζ ^ (p ^ depth)) ^ (p ^ depth / p)
  have hζp : IsPrimitiveRoot ζp p :=
    IsPrimitiveRoot.pow (pow_pos (Fact.out : p.Prime).pos depth) hRoot
      (Nat.div_mul_cancel (dvd_pow_self p hs.ne')).symm
  let χp : LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q →ₜ* (ZMod p)ˣ :=
    (⟨res, continuous_of_discreteTopology⟩ : (ZMod (p ^ depth))ˣ →ₜ* (ZMod p)ˣ).comp χRaw
  have hχp (u : Gal(SeparableClosure K/K)) : χp (π u) = hζp.autToPow K u := by
    change res (χRaw (π u)) = _
    rw [hRaw u]
    exact autToPow_unitsMap_of_dvd (dvd_pow_self p hs.ne') hRoot hζp u
  have hτ (hn : n % 2 ≠ 0) :
      ¬ IsSquare (res (χ (TamePresentation.tau (p ^ f))) : ZMod p) := by
    have hodd : Odd (Module.finrank ℚ_[p] K) := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp hn)
    exact ((actualPadicFiniteExtension_tameCharacter_inertia_parity
      p (ne_of_gt hp) K Q hζp (p ^ f) eT hDegree χp hχp).2 hodd).1
  obtain ⟨g, β, a, b, hg, hβ, hσ, hpow, hab⟩ := exists_tamePresentationParameters
    p f depth n hp (padicFiniteExtension_degree_formula p K).2.1 hs χ hτ
  refine ⟨depth, hs, g, β, a, b, eT, hFrob, hInertia, hDegree,
    ⟨hFixed, hMoved, ζ ^ (p ^ depth), hRoot, χ, hs, hAction, hg, hβ, hσ, hpow, hab⟩, ?_⟩
  exact exists_actualPadicFiniteExtension_markedEquiv p K depth hp hs Q
    g β a b eT hDegree hFixed hMoved hRoot χ hAction hg hβ hσ hpow hab

end JannsenWingberg.Arithmetic
