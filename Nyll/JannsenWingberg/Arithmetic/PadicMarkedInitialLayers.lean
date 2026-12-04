/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ModelInitialLayerComparison
public import Nyll.JannsenWingberg.Arithmetic.LocalTameSection
public import Nyll.JannsenWingberg.Arithmetic.PadicDegreeFormula
public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.MarkedRegularBockstein
public import Nyll.JannsenWingberg.Arithmetic.ModelMarkedCupForm
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedTraceNormalization
public import Nyll.JannsenWingberg.Lifting.ModelScalarFirstLayer
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # Marked initial wild layers over a finite p-adic extension -/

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

/-- The selected arithmetic evaluation data and the selected normalized model trace
give the same integral cup and Bockstein comparison, including both marked
coordinates and the evaluation at the original unramified element. -/
private theorem exists_actualPadicFiniteExtension_markedCupComparison
    (hp : 2 < p) (hDepth : 0 < depth)
    [instCharZero : CharZero K]
    [instLocal : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier]
    [galTop : IsTopologicalGroup Gal(SeparableClosure K/K)]
    [galLC : LocallyCompactSpace Gal(SeparableClosure K/K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [QK.IsMaximal] : by
  exact
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let n := Module.finrank ℚ_[p] K
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK
    let hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
    let T := TamePresentation.Carrier (p ^ f)
    let R := ZMod (p ^ depth)
    let Qcoef : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    ∀ (g : ℤ_[p]ˣ) (β : T → ℤ_[p]ˣ) (a b : ℤ)
      (eT : T ≃ₜ* LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      let πAr := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
      ∀ (sAr : T →ₜ* Gal(SeparableClosure K/K))
        (hsAr : πAr.comp sAr = ContinuousMonoidHom.id T)
        (ζ : SeparableClosure K) (hζ : IsPrimitiveRoot ζ ((p ^ depth) ^ 2))
        (hRoot : IsPrimitiveRoot (ζ ^ (p ^ depth)) (p ^ depth))
        (χT : T →ₜ* Rˣ)
        (hχRoot : ∀ u : Gal(SeparableClosure K/K), χT (πAr u) = hRoot.autToPow K u)
        (J : OpenNormalSubgroup T) (hJχT : J.toSubgroup ≤ χT.toMonoidHom.ker),
        let Δ := T ⧸ J.toSubgroup
        let χ := QuotientGroup.lift J.toSubgroup χT.toMonoidHom hJχT
        let πX := FiniteExtensionModel.tameProjection p f n depth g β a b hf
        let sX := FiniteExtensionModel.tameSection p f n depth g β a b
        let hsX := FiniteExtensionModel.tameProjection_comp_tameSection p f n depth g β a b hf
        let XModel := (markedPreimage πX J).toSubgroup
        let UAr := (markedPreimage πAr J).toOpenSubgroup
        let XAr := UAr.toSubgroup
        let ρAr := sectionConjugationH1 (p ^ depth) πAr sAr hsAr J.toSubgroup
        let ρModel := sectionConjugationH1 (p ^ depth) πX sX hsX J.toSubgroup
        ∀ (kStage : ℕ)
          (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) 1 kStage)
          (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
          (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
            PadicInt.toZModPow depth (g : ℤ_[p]))
          (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
          (hβGlobal : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
            (↑((χ (quotientProj J t))⁻¹) : R))
          (hβseq : ∀ j : ℕ, PadicInt.toZModPow depth
            (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
              (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
          (χ₂ : Δ →* (ZMod (p ^ (depth * 2)))ˣ)
          (hχ₂σ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) :
            ZMod (p ^ (depth * 2))) = PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
          (hχ₂τ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
          (hβ₂ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
            (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
              (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
                ZMod (p ^ (depth * 2))) ^ j)
          (uM : XModel) (xM : Fin (n + 1) → XModel)
          (huM : uM.val = sX
            (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod 1 kStage))
          (hxM : ∀ i, (xM i).val = FiniteExtensionModel.generator p f n depth g β a b (.inr i))
          (E : ContinuousH1ZMod (p := p ^ depth) (G := XModel) ≃ₗ[R]
            (R × R × (Fin n → Δ → R)))
          (hEvalM : ∀ c, E c = (c (Additive.ofMul uM), c (Additive.ofMul (xM 0)),
            fun i δ => c (Additive.ofMul (MulAut.conjNormal (sX (reps δ)) (xM i.succ)))))
          (trM : continuousCohomologyZModPLifted (p ^ depth) XModel 2 →ₗ[R] R)
          (htrM : Function.Injective trM)
          (hNormM : trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
            (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1),
          let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
          let ηp := (Units.map red.toMonoidHom).comp χ⁻¹
          (n % 2 ≠ 0 → Odd f ∧
            ηp (quotientProj J (TamePresentation.tau (p ^ f))) ^ ((p - 1) / 2) = -1 ∧
            IsSquare (-(ηp (quotientProj J (TamePresentation.sigma (p ^ f)) *
              quotientProj J (TamePresentation.tau (p ^ f)) ^ a) : ZMod p)) ∧
            ¬ IsSquare (-(ηp (quotientProj J (TamePresentation.sigma (p ^ f)) *
              quotientProj J (TamePresentation.tau (p ^ f)) ^ b) : ZMod p))) →
          ∀ (aAr gAr : XAr) (_ : hζ.autToPow K aAr.val = 1)
            (_ : (hζ.autToPow K gAr.val : ZMod ((p ^ depth) ^ 2)) =
              1 - ((p ^ depth : ℕ) : ZMod ((p ^ depth) ^ 2)))
            (dAr : XAr →ₜ* ClassFormation.ZHatMul)
            (zAr : ContinuousH1ZMod (p := (p ^ depth) ^ 2) (G := XAr))
            (_ : dAr aAr = Multiplicative.ofAdd (1 : ClassFormation.ZHat))
            (_ : ∀ (u : Gal(SeparableClosure K/K)) (x : XAr),
              dAr (MulAut.conjNormal u x) = dAr x)
            (_ : IsMarkedPrimeSquareEvaluationCharacter (p ^ depth) UAr aAr ζ zAr)
            (_ : ∀ (t : T) (x : XAr),
              zAr (Additive.ofMul (MulAut.conjNormal (sAr t) x)) =
                (hζ.autToPow K (sAr t) : ZMod ((p ^ depth) ^ 2)) *
                  zAr (Additive.ofMul x)),
            let νAr : ContinuousH1ZMod (p := p ^ depth) (G := XAr) :=
              (zHatReduction (p ^ depth) Qcoef.pos).comp
                ⟨dAr.toMonoidHom.toAdditive, dAr.continuous_toFun⟩
            let wAr := reduceZModCharacter
              (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) zAr
            (∀ x : XAr, (x : Gal(SeparableClosure K/K)) ∈ P →
              νAr (Additive.ofMul x) = 0) →
            ∃ (trAr : continuousCohomologyZModPLifted (p ^ depth) XAr 2 ≃+ R)
              (eH : ρAr.Equiv ρModel),
              (∀ v z : ContinuousH1ZMod (p := p ^ depth) (G := XAr),
                trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
                  (eH v) (eH z)) =
                  trAr (continuousH1CupProductLifted (p := p ^ depth) (G := XAr) v z)) ∧
              (∀ v : ContinuousH1ZMod (p := p ^ depth) (G := XAr),
                trM (integralBockstein (G := XModel) Qcoef (eH v)) =
                  trAr (integralBockstein (G := XAr) Qcoef v)) ∧
              eH νAr = E.symm (1, 0, 0) ∧ eH wAr = E.symm (0, 1, 0) ∧
              (∀ c : ContinuousH1ZMod (p := p ^ depth) (G := XModel),
                eH.symm c (Additive.ofMul aAr) = c (Additive.ofMul uM)) := by
  classical
  intro instResidue f n P hf T R Qcoef g β a b eT hDegree πAr
    sAr hsAr ζ hζ hRoot χT hχRoot J hJχT Δ χ πX sX hsX XModel UAr XAr ρAr ρModel
    kStage hJ reps hReps hχσ hχτ hβGlobal hβseq χ₂ hχ₂σ hχ₂τ hβ₂
    uM xM huM hxM E hEvalM trM htrM hNormM red ηp hOdd
    aAr gAr hRootA hgAr dAr zAr hdA hdInv hzAr hzArAction νAr wAr hνWild
  have hn : 0 < n := Module.finrank_pos
  have hM : 0 < (1 : ℕ) := by decide
  let : LocallyCompactSpace XAr := UAr.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : CompactSpace XModel := isCompact_iff_compactSpace.mp
    (markedPreimage πX J).toOpenSubgroup.isClosed.isCompact
  have hνa : νAr (Additive.ofMul aAr) = 1 := by
    change zHatReduction (p ^ depth) Qcoef.pos (dAr aAr).toAdd = 1
    rw [hdA]
    exact zHatReduction_one _ _
  let ρArp := sectionConjugationH1 p πAr sAr hsAr J.toSubgroup
  let lineInv : Representation R Δ R :=
    (Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χ⁻¹)
  have suppliedArithmetic := exists_padicFiniteExtensionIntegralMarkedRegularBockstein
    p (ne_of_gt hp) K depth hDepth (p ^ f) (dvd_pow_self p hf.ne')
      (ContinuousMulEquiv.refl T) (TamePresentation.degree (p ^ f))
      (ContinuousMonoidHom.ext (fun _ => rfl)) πAr sAr hsAr hζ hRoot χT hχRoot
      J hJχT aAr gAr hRootA hgAr dAr zAr hdA hdInv hzAr hzArAction
  obtain ⟨trAr, bAr, S, θAr, bS, βAr, hCupAr, hAltAr, hEvalAr,
    hCovAr, hSAr, hRegularAr, hθAr, hBockAr, hInvariantAr, hθActionAr, hθgAr,
    hbS, hνBock, hwBock, hβArValue, hβArAction, hβArSurj, hTraceAr,
    hPrimitiveAr, ePlane, hChartAr, hFormAr, hResidualAr⟩ := suppliedArithmetic
  obtain ⟨eFree, τp, Sp, rS, eReduced, eResidual, hLinep, hResidualImage,
    hResidualValue, hSurjS, hKerS, hActionS, hResidualCoords, hResidualFormula,
    hResidualGenerators, trp, bp, bpS, hCupp, hAltp, hCupReduction, hCovp,
    hbpS, hPairS, hFormp⟩ := hResidualAr
  have hHyperbolicBase :=
    exists_padicFiniteExtension_residualHyperbolic_of_integralMarkedPlane
      p (ne_of_gt hp) K depth hDepth QK
  have hHyperbolicTame := @hHyperbolicBase eT hDegree sAr hsAr J
  have hHyperbolicCharacter :=
    @hHyperbolicTame χT (ζ ^ (p ^ depth)) hRoot hχRoot hJχT
  have hHyperbolicMarks := @hHyperbolicCharacter νAr wAr aAr hνa hνWild
  have hHyperbolicPlane := @hHyperbolicMarks S ePlane hChartAr
  have hHyperbolicReduction :=
    @hHyperbolicPlane τp Sp eReduced eResidual hLinep hResidualCoords
  have hHyperbolicCup := @hHyperbolicReduction trp bp bpS hCupp hAltp
  have suppliedHyperbolic := @hHyperbolicCup hCovp hbpS hFormp
  obtain ⟨Pp, Lp, hProjectiveResidual, iArith, hIArith⟩ := suppliedHyperbolic
  have suppliedComparison := exists_integral_markedCupBockstein_comparison
    p f n depth hf g β a b J hp hn hDepth hM kStage hJ reps hReps
      χ hχσ hχτ hβGlobal χ₂ hχ₂σ hχ₂τ hβ₂
      uM xM huM hxM E hEvalM trM htrM hNormM hOdd
      ρAr ρArp lineInv τp (fun _ _ => rfl) hLinep νAr wAr trAr bAr
      hCupAr hAltAr hCovAr S bS βAr hbS hβArSurj hβArAction hTraceAr
      ePlane hChartAr hFormAr eFree Sp rS eResidual bpS hSurjS
      (fun x hx => (hKerS x).mp hx) hActionS hPairS
      _ Lp.quotient iArith hIArith
  obtain ⟨fReg, eH, hComparisonChart, hCupCompare, hBockCompare, hENu, hEW⟩ :=
    suppliedComparison
  let eHLinear := eH.toLinearEquiv
  have hPointEval (c : ContinuousH1ZMod (p := p ^ depth) (G := XModel)) :
      eHLinear.symm c (Additive.ofMul aAr) = c (Additive.ofMul uM) := by
    calc
      eHLinear.symm c (Additive.ofMul aAr) = bAr wAr (eHLinear.symm c) :=
        (hEvalAr _).symm
      _ = trAr (continuousH1CupProductLifted (p := p ^ depth) (G := XAr)
          wAr (eHLinear.symm c)) := hCupAr _ _
      _ = trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
          (eHLinear wAr) (eHLinear (eHLinear.symm c))) :=
        (hCupCompare wAr (eHLinear.symm c)).symm
      _ = trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
          (E.symm (0, 1, 0)) c) :=
        congrArg₂
          (fun v z : ContinuousH1ZMod (p := p ^ depth) (G := XModel) =>
            trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel) v z))
          hEW (eHLinear.apply_symm_apply c)
      _ = c (Additive.ofMul uM) := integral_modelMarkedCup_eq_markedEvaluation
        p f n depth hf g β a b J hp hM kStage hJ reps hReps χ hχσ hχτ hβseq
          uM xM huM hxM E hEvalM trM hNormM c
  exact ⟨trAr, eH, hCupCompare, hBockCompare, hENu, hEW, hPointEval⟩

/-- For each finite model quotient, the original marked arithmetic data give
the first two wild layers with the prescribed tame marking. -/
theorem exists_actualPadicFiniteExtension_markedInitialLayers
    (hp : 2 < p) (hDepth : 0 < depth)
    [instCharZero : CharZero K]
    [instLocal : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier]
    [galTop : IsTopologicalGroup Gal(SeparableClosure K/K)]
    [galLC : LocallyCompactSpace Gal(SeparableClosure K/K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [QK.IsMaximal] :
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let n := Module.finrank ℚ_[p] K
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK
    let hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
    let T := TamePresentation.Carrier (p ^ f)
    let R := ZMod (p ^ depth)
    ∀ (g : ℤ_[p]ˣ) (β : T → ℤ_[p]ˣ) (a b : ℤ)
      (eT : T ≃ₜ* LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      let πAr := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
      ∀ (ζ : SeparableClosure K) (hζ : IsPrimitiveRoot ζ ((p ^ depth) ^ 2))
        (hRoot : IsPrimitiveRoot (ζ ^ (p ^ depth)) (p ^ depth))
        (χT : T →ₜ* Rˣ)
        (_hχRoot : ∀ u : Gal(SeparableClosure K/K), χT (πAr u) = hRoot.autToPow K u)
        (_hχTσ : (χT (TamePresentation.sigma (p ^ f)) : R) =
          PadicInt.toZModPow depth (g : ℤ_[p]))
        (_hχTτ : χT (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1)
        (_hβT : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
          (↑((χT t)⁻¹) : R))
        (_hβTseq : ∀ j : ℕ, PadicInt.toZModPow depth
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((χT (TamePresentation.tau (p ^ f)))⁻¹) : R) ^ j)
        (ψ : T →ₜ* (ZMod (p ^ (depth * 2)))ˣ)
        (_hψσ : ψ (TamePresentation.sigma (p ^ f)) =
          Units.map (PadicInt.toZModPow (depth * 2)).toMonoidHom g)
        (_hψτPower : ψ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1)
        (_hβ₂T : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((ψ (TamePresentation.tau (p ^ f)))⁻¹) : ZMod (p ^ (depth * 2))) ^ j),
        let res := ZMod.unitsMap (dvd_pow_self p hDepth.ne')
        let ηT := res.comp χT.toMonoidHom⁻¹
        let E₂ : ZMod (p ^ (depth * 2)) ≃+* ZMod ((p ^ depth) ^ 2) :=
          ZMod.ringEquivCongr (pow_mul p depth 2)
        ∀ (_hOddT : n % 2 ≠ 0 → Odd f ∧
          ηT (TamePresentation.tau (p ^ f)) ^ ((p - 1) / 2) = -1 ∧
          IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
            TamePresentation.tau (p ^ f) ^ a) : ZMod p)) ∧
          ¬ IsSquare (-(ηT (TamePresentation.sigma (p ^ f) *
            TamePresentation.tau (p ^ f) ^ b) : ZMod p)))
          (sAr : T →ₜ* Gal(SeparableClosure K/K))
          (_hsAr : πAr.comp sAr = ContinuousMonoidHom.id T)
          (_hψRoot : ∀ t : T, hζ.autToPow K (sAr t) = Units.map E₂.toMonoidHom (ψ t))
          (gWild : P)
          (_hgWild : (hζ.autToPow K gWild.val : ZMod ((p ^ depth) ^ 2)) =
            1 - ((p ^ depth : ℕ) : ZMod ((p ^ depth) ^ 2))),
          let GX := FiniteExtensionModel.Carrier p f n depth g β a b
          let πX := FiniteExtensionModel.tameProjection p f n depth g β a b hf
          let hπX := FiniteExtensionModel.tameProjection_surjective p f n depth g β a b hf
          ∀ U : OpenNormalSubgroup GX,
            let H := GX ⧸ U.toSubgroup
            let m := quotientMarking πX hπX U
            let W := m.toMonoidHom.ker
            let S := ambientTerm W (p ^ depth)
            let q₁ := QuotientGroup.mk' (S 1)
            ∃ r : Gal(SeparableClosure K/K) →ₜ* H ⧸ S 1,
              Function.Surjective r ∧
              P.map r.toMonoidHom = W.map q₁ ∧
              (∀ u : Gal(SeparableClosure K/K), ∀ x : H, q₁ x = r u →
                m x = quotientProj (markedImage πX hπX U) (πAr u)) ∧
              ∃ r' : Gal(SeparableClosure K/K) →ₜ* H ⧸ S 2,
                (ambientTransition W (p ^ depth) (by decide : 1 ≤ 2)).comp r' = r := by
  classical
  intro instResidue f n P hf T R g β a b eT hDegree πAr
    ζ hζ hRoot χT hχRoot hχTσ hχTτ hβT hβTseq
    ψ hψσ hψτPower hβ₂T res ηT E₂ hOddT sAr hsAr hψRoot gWild hgWild
    GX πX hπX U
  have hpPrime : p.Prime := Fact.out
  let Qcoef : ℕ+ := ⟨p ^ depth, pow_pos hpPrime.pos depth⟩
  have hKerAr : πAr.toMonoidHom.ker = P :=
    LocalTame.markedProjection_ker 𝒪[K] K (SeparableClosure K) QK (p ^ f) eT
  let sX := FiniteExtensionModel.tameSection p f n depth g β a b
  have hsX : πX.comp sX = ContinuousMonoidHom.id T :=
    FiniteExtensionModel.tameProjection_comp_tameSection p f n depth g β a b hf
  let H := GX ⧸ U.toSubgroup
  let : DiscreteTopology H := QuotientGroup.discreteTopology U.isOpen
  let qU : GX →ₜ* H := quotientProj U
  let cU : T →ₜ* H := qU.comp sX
  let V : OpenNormalSubgroup Gal(SeparableClosure K/K) :=
    OpenNormalSubgroup.ker (cU.comp πAr)
  have hM : 0 < (1 : ℕ) := by decide
  have suppliedStage := exists_cofinalMarkedIntegralEvaluationData (K := K)
    p depth hDepth (p ^ f) (Nat.one_lt_pow hf.ne' hpPrime.one_lt)
      (dvd_pow_self p hf.ne') (ContinuousMulEquiv.refl T) πAr sAr hsAr
      hζ hRoot χT hχRoot hM V
  obtain ⟨_, kStage, J, hJ, hJχ, hS, hJV, _, hMarked⟩ := suppliedStage
  let Δ := T ⧸ J.toSubgroup
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  let : DiscreteTopology Δ := QuotientGroup.discreteTopology J.isOpen
  let DX := markedPreimage πX J
  let XModel := DX.toSubgroup
  let UAr := (markedPreimage πAr J).toOpenSubgroup
  let XAr := UAr.toSubgroup
  let : LocallyCompactSpace XAr := UAr.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : CompactSpace XModel :=
    isCompact_iff_compactSpace.mp DX.toOpenSubgroup.isClosed.isCompact
  have hSection (t : T) (ht : t ∈ J.toSubgroup) : qU (sX t) = 1 := by
    have hkill : cU (πAr (sAr t)) = 1 := hJV ht
    exact (congrArg cU (DFunLike.congr_fun hsAr t)).symm.trans hkill
  have hModelImage : XModel.map qU.toMonoidHom =
      πX.toMonoidHom.ker.map qU.toMonoidHom := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hπx : πX x ∈ J.toSubgroup := hx
      have hπs : πX (sX (πX x)) = πX x := DFunLike.congr_fun hsX _
      refine ⟨x * (sX (πX x))⁻¹, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · change πX (x * (sX (πX x))⁻¹) = 1
        rw [map_mul, map_inv, hπs, mul_inv_cancel]
      · change qU (x * (sX (πX x))⁻¹) = qU x
        rw [map_mul, map_inv, hSection (πX x) hπx, inv_one, mul_one]
    · apply Subgroup.map_mono
      intro x hx
      change πX x ∈ J.toSubgroup
      rw [show πX x = 1 from MonoidHom.mem_ker.mp hx]
      exact J.one_mem
  let I := markedImage πX hπX U
  let marking := quotientMarking πX hπX U
  have hI : I.toSubgroup = U.toSubgroup.map πX.toMonoidHom := rfl
  have hWildImage : πX.toMonoidHom.ker.map qU.toMonoidHom =
      marking.toMonoidHom.ker := by
    have hMapIncl : U.toSubgroup ≤ I.toSubgroup.comap πX.toMonoidHom := by
      rw [hI]
      exact Subgroup.le_comap_map πX.toMonoidHom U.toSubgroup
    symm
    change (QuotientGroup.map U.toSubgroup I.toSubgroup πX.toMonoidHom hMapIncl).ker = _
    rw [QuotientGroup.ker_map, hI, Subgroup.comap_map_eq, Subgroup.map_sup,
      QuotientGroup.map_mk'_self, bot_sup_eq]
    exact congrArg (fun q : GX →* H => πX.toMonoidHom.ker.map q)
      (OpenNormalSubgroup.quotientProj_toMonoidHom U).symm
  have hImage : XModel.map qU.toMonoidHom = marking.toMonoidHom.ker :=
    hModelImage.trans hWildImage
  have hJχT : J.toSubgroup ≤ χT.toMonoidHom.ker := hJχ
  let χ : Δ →* Rˣ := QuotientGroup.lift J.toSubgroup χT.toMonoidHom hJχT
  have hχ (t : T) : χ (quotientProj J t) = χT t := rfl
  have hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]) := hχTσ
  have hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1 := hχTτ
  have hβGlobal (t : T) : PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R) := hβT t
  have hβseq (j : ℕ) : PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j := hβTseq j
  have hJψ : J.toSubgroup ≤ ψ.toMonoidHom.ker := by
    intro t ht
    apply MonoidHom.mem_ker.mpr
    have he : Units.map E₂.toMonoidHom (ψ t) = 1 :=
      (hψRoot t).symm.trans (hS ⟨t, ht⟩)
    exact (Units.map_injective (f := E₂.toMonoidHom) E₂.injective)
      (he.trans (map_one (Units.map E₂.toMonoidHom)).symm)
  let χ₂ : Δ →* (ZMod (p ^ (depth * 2)))ˣ :=
    QuotientGroup.lift J.toSubgroup ψ.toMonoidHom hJψ
  have hχ₂σ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) :
      ZMod (p ^ (depth * 2))) = PadicInt.toZModPow (depth * 2) (g : ℤ_[p]) :=
    congrArg Units.val hψσ
  have hχ₂τ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1 := hψτPower
  have hβ₂ (j : ℕ) : PadicInt.toZModPow (depth * 2)
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
          ZMod (p ^ (depth * 2))) ^ j := hβ₂T j
  obtain ⟨aAr, dAr, zAr, haAr, hdA, hdWild, hdInv, hEvalArPoint,
    hRootA, hzAr, hzArAction⟩ := hMarked
  let gAr : XAr := ⟨gWild.val, by
    change πAr gWild.val ∈ J.toSubgroup
    have hgKer : gWild.val ∈ πAr.toMonoidHom.ker := hKerAr.symm ▸ gWild.property
    rw [show πAr gWild.val = 1 from MonoidHom.mem_ker.mp hgKer]
    exact J.one_mem⟩
  have hgAr : (hζ.autToPow K gAr.val : ZMod ((p ^ depth) ^ 2)) =
      1 - ((p ^ depth : ℕ) : ZMod ((p ^ depth) ^ 2)) := hgWild
  let νAr : ContinuousH1ZMod (p := p ^ depth) (G := XAr) :=
    (zHatReduction (p ^ depth) Qcoef.pos).comp
      ⟨dAr.toMonoidHom.toAdditive, dAr.continuous_toFun⟩
  let wAr := reduceZModCharacter
    (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) zAr
  have hνWild (x : XAr) (hx : (x : Gal(SeparableClosure K/K)) ∈ P) :
      νAr (Additive.ofMul x) = 0 := by
    have hxKer : (x : Gal(SeparableClosure K/K)) ∈ πAr.toMonoidHom.ker := hKerAr.symm ▸ hx
    change zHatReduction (p ^ depth) Qcoef.pos (dAr x).toAdd = 0
    rw [hdWild x hxKer]
    exact map_zero _
  have suppliedRepresentatives :=
    (OpenNormalSubgroup.quotientProj_surjective J).hasRightInverse
  obtain ⟨reps, hReps⟩ := suppliedRepresentatives
  let mReg := Fintype.card (Fin n × Δ)
  let ε : Fin mReg ≃ Fin n × Δ := (Fintype.equivFin (Fin n × Δ)).symm
  have suppliedModelFirstLayer :=
    FiniteExtensionModel.exists_integralFirstLayerPresentation p f n depth hf g β a b J
      hp hM kStage hJ reps hReps χ hχσ hχτ hβseq (Model.scalarFirstCoordinatesIndex ε)
  obtain ⟨uM, xM, E, rM, huM, hxM, hEvalM, hrM, hKerM, hUM, hX0M, hXiM, C, hCM⟩ :=
    suppliedModelFirstLayer
  have suppliedRawTrace :=
    FiniteExtensionModel.exists_injective_modelH2_primePower_trace_on_tamePreimage
      p hp f n depth depth hf le_rfl g β a b J reps hReps χ hχσ hχτ hβseq
  obtain ⟨tr₀, htr₀, _⟩ := suppliedRawTrace
  have suppliedNormalizedTrace :=
    FiniteExtensionModel.exists_normalized_integral_markedH2Trace
      p f n depth hf g β a b J hp hM kStage hJ reps hReps χ hχσ hχτ hβseq
        uM xM E huM hxM hEvalM tr₀ htr₀
  obtain ⟨traceUnit, trM, htrMScale, htrM, hNormM⟩ := suppliedNormalizedTrace
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
  let ηp : Δ →* (ZMod p)ˣ := (Units.map red.toMonoidHom).comp χ⁻¹
  have hηp (t : T) : ηp (quotientProj J t) = ηT t := rfl
  have hOdd : n % 2 ≠ 0 → Odd f ∧
      ηp (quotientProj J (TamePresentation.tau (p ^ f))) ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(ηp (quotientProj J (TamePresentation.sigma (p ^ f)) *
        quotientProj J (TamePresentation.tau (p ^ f)) ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(ηp (quotientProj J (TamePresentation.sigma (p ^ f)) *
        quotientProj J (TamePresentation.tau (p ^ f)) ^ b) : ZMod p)) := by
    intro hnOdd
    simpa only [← map_zpow, ← map_mul, hηp] using hOddT hnOdd
  have hComparisonBase := exists_actualPadicFiniteExtension_markedCupComparison
    p K depth hp hDepth QK
  have hComparisonTame :=
    @hComparisonBase g β a b eT hDegree sAr hsAr ζ hζ hRoot χT hχRoot J hJχT
  have hComparisonCharacters :=
    @hComparisonTame kStage hJ reps hReps hχσ hχτ hβGlobal hβseq χ₂ hχ₂σ hχ₂τ hβ₂
  have hComparisonModel :=
    @hComparisonCharacters uM xM huM hxM E hEvalM trM htrM hNormM hOdd
  have suppliedComparison :=
    @hComparisonModel aAr gAr hRootA hgAr dAr zAr hdA hdInv hzAr hzArAction hνWild
  obtain ⟨trAr, eH, hCupCompare, hBockCompare, hENu, hEW, hPointEval⟩ := suppliedComparison
  let χ₂sq : Δ →* (ZMod ((p ^ depth) ^ 2))ˣ :=
    (Units.map E₂.toMonoidHom).comp χ₂
  have hzScalar (t : T) (x : XAr) :
      zAr (Additive.ofMul (MulAut.conjNormal (sAr t) x)) =
        (χ₂sq (quotientProj J t) : ZMod ((p ^ depth) ^ 2)) *
          zAr (Additive.ofMul x) := by
    exact (hzArAction t x).trans
      (congrArg (fun u : (ZMod ((p ^ depth) ^ 2))ˣ =>
        (u : ZMod ((p ^ depth) ^ 2)) * zAr (Additive.ofMul x)) (hψRoot t))
  have hνWildKernel (x : XAr) (hx : x.val ∈ πAr.toMonoidHom.ker) :
      νAr (Additive.ofMul x) = 0 := hνWild x (hKerAr ▸ hx)
  have suppliedLayers := exists_markedInitialLayers_of_selectedComparison
    p f n depth hf g β a b hp πAr sAr hsAr J kStage hJ reps hReps χ hχσ hχτ hβseq
      χ₂ hχ₂σ hχ₂τ hβ₂ mReg ε uM xM E huM hxM hEvalM
      rM hrM hKerM hUM hX0M hXiM C hCM trM htrM hNormM
      aAr haAr νAr hνWildKernel zAr hzScalar
      trAr eH hCupCompare hBockCompare hENu hEW hPointEval U hImage hSection
  simpa only [hKerAr] using suppliedLayers

end JannsenWingberg.Arithmetic
