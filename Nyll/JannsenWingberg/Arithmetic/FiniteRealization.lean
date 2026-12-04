/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedTwoLayerRecognition
public import Nyll.JannsenWingberg.Arithmetic.PadicMarkedInitialLayers
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.PadicDegreeFormula
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTameCharacter
public import Nyll.JannsenWingberg.Arithmetic.LocalTameCyclotomicSection
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicOrientationFromDepth
public import Nyll.JannsenWingberg.Tame.Teichmuller

/-! # The marked Jannsen–Wingberg realization over a finite p-adic extension -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ArithmeticTame CyclotomicMarking LowerQCentral

variable (p : ℕ) [Fact p.Prime]

open LocalFieldTheory
open scoped ValuativeRel

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
variable (depth : ℕ)

open ClassFieldTower.ProP ClassFieldTower.Cohomology ContinuousCohomology ClassFormation
open scoped MonoidAlgebra IsMulCommutative

attribute [local instance] continuousH1ZModModule

/-- The actual finite p-adic field and the caller's original admissible parameters
give the full absolute Galois group with its entire prescribed tame marking.
For each finite quotient a single cofinal tame stage supplies both the arithmetic
marked evaluation data and the model's wild image. The initial two layers are
constructed from the retained integral cup and Bockstein comparison. -/
theorem exists_actualPadicFiniteExtension_markedEquiv
    (hp : 2 < p) (hDepth : 0 < depth)
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [QK.IsMaximal] :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let n := Module.finrank ℚ_[p] K
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK
    let hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
    ∀ (g : ℤ_[p]ˣ)
      (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
      (eT : TamePresentation.Carrier (p ^ f) ≃ₜ*
        LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
        (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      let πAr := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
      (∀ i ≤ depth, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ i) →
        ∀ u ∈ P, u ζ = ζ) →
      (∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (depth + 1)) ∧
        ∃ u ∈ P, u ζ ≠ ζ) →
      ∀ {ζQ : SeparableClosure K} (hζQ : IsPrimitiveRoot ζQ (p ^ depth))
        (χT : TamePresentation.Carrier (p ^ f) →ₜ* (ZMod (p ^ depth))ˣ),
        (∀ u : Gal(SeparableClosure K/K), χT (πAr u) = hζQ.autToPow K u) →
        (χT (TamePresentation.sigma (p ^ f)) : ZMod (p ^ depth)) =
          PadicInt.toZModPow depth (g : ℤ_[p]) →
        (∀ t, PadicInt.toZModPow depth (β t : ℤ_[p]) =
          (↑((χT t)⁻¹) : ZMod (p ^ depth))) →
        β (TamePresentation.sigma (p ^ f)) = g⁻¹ →
        let res := ZMod.unitsMap (dvd_pow_self p hDepth.ne')
        let ηT := res.comp χT.toMonoidHom⁻¹
        let h := teichmullerUnits p (res (χT (TamePresentation.tau (p ^ f))))
        (∀ j : ℤ, β (TamePresentation.tau (p ^ f) ^ j) = h ^ (-j)) →
        (n % 2 ≠ 0 →
          IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
            TamePresentation.tau (p ^ f) ^ a) : ZMod p)) ∧
          ¬ IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
            TamePresentation.tau (p ^ f) ^ b) : ZMod p))) →
        ∃ e : Gal(SeparableClosure K/K) ≃ₜ*
            FiniteExtensionModel.Carrier p f n depth g β a b,
          (FiniteExtensionModel.tameProjection p f n depth g β a b hf).comp
            (ContinuousMonoidHom.toContinuousMonoidHom e) = πAr := by
  classical
  intro instCharZero instLocal instResidue f n P hf g β a b eT hDegree πAr
    hFixed hMoved ζQ hζQ χT hAction hχTσ hβT hβσ res ηT h hβτ hExponents
  have hpPrime : p.Prime := Fact.out
  let T := TamePresentation.Carrier (p ^ f)
  let R := ZMod (p ^ depth)
  let : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hpPrime.ne_zero⟩
  let : ∀ i : ℕ, HasEnoughRootsOfUnity (SeparableClosure K) (p ^ i) := fun _ => inferInstance
  let : NeZero (((p ^ depth) ^ 2 : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero depth hpPrime.ne_zero))⟩
  let : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : LocallyCompactSpace Gal(SeparableClosure K/K) :=
    ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact K
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) ((p ^ depth) ^ 2)
  have hRoot : IsPrimitiveRoot (ζ ^ (p ^ depth)) (p ^ depth) :=
    IsPrimitiveRoot.pow (pow_pos (pow_pos hpPrime.pos depth) 2) hζ (pow_two (p ^ depth))
  have hχRoot (u : Gal(SeparableClosure K/K)) :
      χT (πAr u) = hRoot.autToPow K u := by
    apply (hAction u).trans
    simpa only [ZMod.unitsMap_self, MonoidHom.id_apply] using
      (autToPow_unitsMap_of_dvd (dvd_refl (p ^ depth)) hζQ hRoot u)
  have hg : Units.map (PadicInt.toZModPow depth).toMonoidHom g =
      χT (TamePresentation.sigma (p ^ f)) := Units.ext hχTσ.symm
  have hχTτ : χT (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1 :=
    tame_character_inertia_pow_pred_eq_one p f depth hf hDepth χT.toMonoidHom
  have hβTseq (j : ℕ) : PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χT (TamePresentation.tau (p ^ f)))⁻¹) : R) ^ j := by
    rw [hβT, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨ψ, hψ, hψσ, hψτ⟩ := exists_marked_tame_character_lift
    p f depth (depth * 2) hf hDepth (by omega) χT g hg
  have hψτPower : ψ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1 :=
    tame_character_inertia_pow_pred_eq_one p f (depth * 2) hf (by omega) ψ.toMonoidHom
  have hβ₂T (j : ℕ) : PadicInt.toZModPow (depth * 2)
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((ψ (TamePresentation.tau (p ^ f)))⁻¹) : ZMod (p ^ (depth * 2))) ^ j := by
    have hMark : β (TamePresentation.tau (p ^ f) ^ j) = (h⁻¹) ^ j := by
      have hInteger := hβτ (j : ℤ)
      rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow] at hInteger
      exact hInteger
    change (↑(Units.map (PadicInt.toZModPow (depth * 2)).toMonoidHom
      (β (TamePresentation.tau (p ^ f) ^ j))) : ZMod (p ^ (depth * 2))) = _
    rw [hMark, map_pow, map_inv, ← hψτ, Units.val_pow_eq_pow_val]
  let E₂ : ZMod (p ^ (depth * 2)) ≃+* ZMod ((p ^ depth) ^ 2) :=
    ZMod.ringEquivCongr (pow_mul p depth 2)
  let ψ₂ : T →ₜ* (ZMod ((p ^ depth) ^ 2))ˣ :=
    (⟨Units.map E₂.toMonoidHom, continuous_of_discreteTopology⟩ :
      (ZMod (p ^ (depth * 2)))ˣ →ₜ* (ZMod ((p ^ depth) ^ 2))ˣ).comp ψ
  let χRaw := χT.comp (ContinuousMonoidHom.toContinuousMonoidHom eT.symm)
  have hχRaw (u : Gal(SeparableClosure K/K)) :
      χRaw (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK u) =
        hRoot.autToPow K u := hχRoot u
  have hOddT : n % 2 ≠ 0 → Odd f ∧
      ηT (TamePresentation.tau (p ^ f)) ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
        TamePresentation.tau (p ^ f) ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
        TamePresentation.tau (p ^ f) ^ b) : ZMod p)) := by
    intro hnMod
    have hnOdd : Odd n := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp hnMod)
    have hfOdd : Odd f := by
      have hProduct : Odd (Module.finrank ℚ_[p] K) := hnOdd
      rw [(padicFiniteExtension_degree_formula p K).2.2.1] at hProduct
      exact (Nat.odd_mul.mp hProduct).2
    let ζp := (ζ ^ (p ^ depth)) ^ (p ^ depth / p)
    have hζp : IsPrimitiveRoot ζp p :=
      IsPrimitiveRoot.pow (pow_pos hpPrime.pos depth) hRoot
        (Nat.div_mul_cancel (dvd_pow_self p hDepth.ne')).symm
    let χpRaw : LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK →ₜ* (ZMod p)ˣ :=
      (⟨res, continuous_of_discreteTopology⟩ : (ZMod (p ^ depth))ˣ →ₜ* (ZMod p)ˣ).comp χRaw
    have hχpRaw (u : Gal(SeparableClosure K/K)) :
        χpRaw (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK u) =
          hζp.autToPow K u := by
      change res (χRaw (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK u)) = _
      rw [hχRaw]
      exact autToPow_unitsMap_of_dvd (dvd_pow_self p hDepth.ne') hRoot hζp u
    have hχpValue (t : T) : χpRaw (eT t) = res (χT t) := by
      change res (χT (eT.symm (eT t))) = res (χT t)
      rw [eT.symm_apply_apply]
    obtain ⟨_, hParity⟩ := actualPadicFiniteExtension_tameCharacter_inertia_parity
      p (ne_of_gt hp) K QK hζp (p ^ f) eT hDegree χpRaw hχpRaw
    have hHalf : res (χT (TamePresentation.tau (p ^ f))) ^ ((p - 1) / 2) = -1 := by
      rw [← hχpValue]
      exact (hParity hnOdd).2.1
    have hInverseHalf : ηT (TamePresentation.tau (p ^ f)) ^ ((p - 1) / 2) = -1 := by
      change res ((χT (TamePresentation.tau (p ^ f)))⁻¹) ^ ((p - 1) / 2) = -1
      rw [map_inv, inv_pow]
      exact (congrArg (fun u : (ZMod p)ˣ => u⁻¹) hHalf).trans (by
        apply Units.ext
        simp only [Units.val_neg, Units.val_one, inv_neg_one])
    exact ⟨hfOdd, hInverseHalf, hExponents hnMod⟩
  have hψ₂ (t : T) :
      ZMod.unitsMap (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) (ψ₂ t) =
        χRaw (eT t) := by
    have hRing :
        (ZMod.castHom (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0))
          (ZMod (p ^ depth))).comp E₂.toRingHom =
          ZMod.castHom (Nat.pow_dvd_pow p (by omega : depth ≤ depth * 2))
            (ZMod (p ^ depth)) := RingHom.ext_zmod _ _
    have hMap :
        ZMod.unitsMap (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) (ψ₂ t) =
          ZMod.unitsMap (Nat.pow_dvd_pow p (by omega : depth ≤ depth * 2)) (ψ t) := by
      apply Units.ext
      exact DFunLike.congr_fun hRing (ψ t : ZMod (p ^ (depth * 2)))
    exact (hMap.trans (hψ t)).trans (congrArg χT (eT.symm_apply_apply t)).symm
  obtain ⟨sAr, hsAr, hsArProjection, hψRootHom⟩ :=
    LocalTame.exists_section_with_cyclotomic_action 𝒪[K] K (SeparableClosure K) QK
      p (p ^ f) hp (dvd_pow_self p hf.ne') eT depth hDepth
        (hFixed depth le_rfl) hMoved hζ hRoot χRaw hχRaw ψ₂ hψ₂
  have hψRoot (t : T) : hζ.autToPow K (sAr t) = Units.map E₂.toMonoidHom (ψ t) :=
    DFunLike.congr_fun hψRootHom t
  obtain ⟨_, gWild, hgWild⟩ := primePower_scalarOrientation_of_fixed_depth hp
    P depth hDepth (hFixed depth le_rfl) hMoved hζ
  apply exists_padicFiniteExtension_markedEquiv_of_initial_twoLayers
    p K f depth hf g β a b hp hDepth QK eT hFixed hMoved hRoot χT
      hχRoot hχTσ hχTτ hβTseq
  intro U
  exact exists_actualPadicFiniteExtension_markedInitialLayers
    (p := p) (K := K) (depth := depth)
    (instCharZero := instCharZero) (instLocal := instLocal)
    (galTop := inferInstance) (galLC := inferInstance)
    hp hDepth QK g β a b eT hDegree ζ hζ hRoot χT
    hχRoot hχTσ hχTτ hβT hβTseq ψ hψσ hψτPower hβ₂T
    hOddT sAr hsAr hψRoot gWild hgWild U

end JannsenWingberg.Arithmetic
