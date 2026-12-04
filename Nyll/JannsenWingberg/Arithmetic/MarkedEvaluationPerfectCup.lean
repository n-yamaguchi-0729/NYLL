/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCup
public import Nyll.JannsenWingberg.Arithmetic.MarkedPerfectCup
public import Nyll.JannsenWingberg.Arithmetic.OpenIntegralPerfectCup
import Nyll.JannsenWingberg.Cohomology.MarkedCupAction

/-! # The marked arithmetic evaluation class in the normalized perfect cup -/

public section

open ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory LocalFieldTheory
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

open CyclotomicMarking

noncomputable section

attribute [local instance] continuousH1ZModModule

section Integral

universe u

variable {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local instance : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

local instance : IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance (U : OpenSubgroup Gal(SeparableClosure K/K)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

/-- For every odd coefficient, the original square-coefficient character reduces
to the evaluation-dual vector of the perfect alternating cup with the same
primitive-root trace. The displayed character is also its cyclic Bockstein lift. -/
theorem exists_openMarkedIntegralEvaluationPerfectCup (hOdd : Odd (n : ℕ))
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((n : ℕ) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (n : ℕ)) = ζ ^ (n : ℕ))
    (z : ContinuousH1ZMod (p := (n : ℕ) ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter (n : ℕ) U a ζ z) :
    let w := reduceZModCharacter (dvd_pow_self (n : ℕ) (by decide : (2 : ℕ) ≠ 0)) z
    let H := ContinuousH1ZMod (p := (n : ℕ)) (G := U)
    let E : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField U.toSubgroup
    ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K E := hFinite
      let _ : TopologicalSpace E :=
        (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
      let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      let _ : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      let _ : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
      let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE (n : ℕ)),
        (ζE : SeparableClosure K) = ζ ^ (n : ℕ) ∧
        let trE : continuousCohomologyZModPLifted (n : ℕ) Gal(SeparableClosure E/E) 2 ≃+
            ZMod (n : ℕ) :=
          integralH2TraceAtPrimitiveRoot E n (Nat.cast_ne_zero.mpr n.pos.ne') hζE
        let tr : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ) :=
          (continuousCohomologyZModPLiftedLinearEquiv (p := n) A 2).toAddEquiv.trans trE
        ∃ b : H ≃ₗ[ZMod (n : ℕ)] (H →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ)),
          (∀ x y, b x y = tr (continuousH1CupProductLifted (p := n) (G := U) x y)) ∧
          (∀ c, b c c = 0) ∧ (∀ c : H, b w c = c (Additive.ofMul a)) ∧
          integralBockstein n w = 0 := by
  intro w H E
  obtain ⟨hFinite, hFix, data⟩ :=
    exists_openMarkedIntegralEvaluationTrace n U a hζ hFixed z hz
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instTopology instVal instLocal instCommSemiring instClosureAlgebra A
  obtain ⟨ζE, hζE, hValue, data⟩ := data
  refine ⟨ζE, hζE, hValue, ?_⟩
  intro trE tr
  obtain ⟨hEval, hBock⟩ := data
  obtain ⟨b, hb, hAlt⟩ := exists_perfectIntegralCup_of_groupEquiv E n
    (Nat.cast_ne_zero.mpr n.pos.ne') hOdd hζE A
  exact ⟨b, hb, hAlt, fun c => (hb w c).trans (hEval c), hBock⟩


/-- The selected actual marked cup has a perfect reduction at every odd divisor.
The smaller trace uses the power of the same fixed-field root and the same
absolute-group equivalence. The original evaluating element, square character,
larger pairing and Bockstein lift are retained. -/
theorem exists_openMarkedIntegralEvaluationPerfectCup_reduction
    (m : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)) (d : ℕ) (hd : (n : ℕ) = d * (m : ℕ))
    (hOdd : Odd (n : ℕ)) (hOddm : Odd (m : ℕ))
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((n : ℕ) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (n : ℕ)) = ζ ^ (n : ℕ))
    (z : ContinuousH1ZMod (p := (n : ℕ) ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter (n : ℕ) U a ζ z) :
    let w := reduceZModCharacter (dvd_pow_self (n : ℕ) (by decide : (2 : ℕ) ≠ 0)) z
    let Hn := ContinuousH1ZMod (p := (n : ℕ)) (G := U)
    let Hm := ContinuousH1ZMod (p := (m : ℕ)) (G := U)
    let E : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField U.toSubgroup
    ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K E := hFinite
      let _ : TopologicalSpace E :=
        (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
      let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      let _ : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      let _ : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
      let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE (n : ℕ)),
        (ζE : SeparableClosure K) = ζ ^ (n : ℕ) ∧
        let trEn : continuousCohomologyZModPLifted (n : ℕ) Gal(SeparableClosure E/E) 2 ≃+
            ZMod (n : ℕ) :=
          integralH2TraceAtPrimitiveRoot E n (Nat.cast_ne_zero.mpr n.pos.ne') hζE
        let trn : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ) :=
          (continuousCohomologyZModPLiftedLinearEquiv (p := n) A 2).toAddEquiv.trans trEn
        let hζm : IsPrimitiveRoot (ζE ^ d) (m : ℕ) := IsPrimitiveRoot.pow n.pos hζE hd
        let trEm : continuousCohomologyZModPLifted (m : ℕ) Gal(SeparableClosure E/E) 2 ≃+
            ZMod (m : ℕ) :=
          integralH2TraceAtPrimitiveRoot E m (Nat.cast_ne_zero.mpr m.pos.ne') hζm
        let trm : continuousCohomologyZModPLifted (m : ℕ) U 2 ≃+ ZMod (m : ℕ) :=
          (continuousCohomologyZModPLiftedLinearEquiv (p := m) A 2).toAddEquiv.trans trEm
        ∃ (bn : Hn ≃ₗ[ZMod (n : ℕ)] (Hn →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ)))
          (bm : Hm ≃ₗ[ZMod (m : ℕ)] (Hm →ₗ[ZMod (m : ℕ)] ZMod (m : ℕ))),
          (∀ x y, bn x y = trn (continuousH1CupProductLifted (p := n) (G := U) x y)) ∧
          (∀ c, bn c c = 0) ∧ (∀ c : Hn, bn w c = c (Additive.ofMul a)) ∧
          integralBockstein n w = 0 ∧
          (∀ x y, bm x y = trm (continuousH1CupProductLifted (p := m) (G := U) x y)) ∧
          (∀ c, bm c c = 0) ∧
          ∀ x y : Hn, ZMod.castHom h (ZMod (m : ℕ)) (bn x y) =
            bm (reduceZModCharacter h x) (reduceZModCharacter h y) := by
  intro w Hn Hm E
  have actualCupSupplier := exists_openMarkedIntegralEvaluationPerfectCup
    (K := K) n hOdd U a hζ hFixed z hz
  obtain ⟨hFinite, hFix, data⟩ := actualCupSupplier
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instTopology instVal instLocal instCommSemiring instClosureAlgebra A
  obtain ⟨ζE, hζE, hValue, data⟩ := data
  refine ⟨ζE, hζE, hValue, ?_⟩
  intro trEn trn hζm trEm trm
  obtain ⟨bn, hCupn, hAltn, hEval, hBock⟩ := data
  obtain ⟨bm, hCupm, hAltm⟩ := exists_perfectIntegralCup_of_groupEquiv E m
    (Nat.cast_ne_zero.mpr m.pos.ne') hOddm hζm A
  refine ⟨bn, bm, hCupn, hAltn, hEval, hBock, hCupm, hAltm, ?_⟩
  intro x y
  let f : Gal(SeparableClosure E/E) →ₜ* U := A
  let rn := continuousH1ZModRestriction (p := (n : ℕ)) f
  let rm := continuousH1ZModRestriction (p := (m : ℕ)) f
  let en := continuousCohomologyZModPLiftedLinearEquiv (p := (n : ℕ)) A 2
  let em := continuousCohomologyZModPLiftedLinearEquiv (p := (m : ℕ)) A 2
  let l := ZMod.castHom h (ZMod (m : ℕ))
  have hRed (c : Hn) :
      reduceZModCharacter h (rn c) = rm (reduceZModCharacter h c) := by
    apply ContinuousAddMonoidHom.ext
    intro g
    rfl
  have hPulln := continuousCohomologyZModPMapLifted_continuousH1Cup (p := (n : ℕ)) f x y
  change en (continuousH1CupProductLifted (p := n) (G := U) x y) =
    continuousH1CupProductLifted (p := n) (G := Gal(SeparableClosure E/E)) (rn x) (rn y) at hPulln
  have hPullm := continuousCohomologyZModPMapLifted_continuousH1Cup (p := (m : ℕ))
    f (reduceZModCharacter h x) (reduceZModCharacter h y)
  change em (continuousH1CupProductLifted (p := m) (G := U)
      (reduceZModCharacter h x) (reduceZModCharacter h y)) =
    continuousH1CupProductLifted (p := m) (G := Gal(SeparableClosure E/E))
      (rm (reduceZModCharacter h x)) (rm (reduceZModCharacter h y)) at hPullm
  have hTrace :
      l (trn (continuousH1CupProductLifted (p := n) (G := U) x y)) =
        trm (continuousH1CupProductLifted (p := m) (G := U)
          (reduceZModCharacter h x) (reduceZModCharacter h y)) := by
    change l (trEn (en (continuousH1CupProductLifted (p := n) (G := U) x y))) =
      trEm (em (continuousH1CupProductLifted (p := m) (G := U)
        (reduceZModCharacter h x) (reduceZModCharacter h y)))
    calc
      _ = l (trEn (continuousH1CupProductLifted (p := n) (G := Gal(SeparableClosure E/E))
          (rn x) (rn y))) := congrArg (fun v => l (trEn v)) hPulln
      _ = trEm (continuousH1CupProductLifted (p := m) (G := Gal(SeparableClosure E/E))
          (reduceZModCharacter h (rn x)) (reduceZModCharacter h (rn y))) :=
        integralH2TraceAtPrimitiveRoot_cup_reduceZModCharacter E m n h d hd hζE hζm
          (rn x) (rn y)
      _ = trEm (continuousH1CupProductLifted (p := m) (G := Gal(SeparableClosure E/E))
          (rm (reduceZModCharacter h x)) (rm (reduceZModCharacter h y))) := by
        have hArguments := congrArg₂
          (fun c₁ c₂ : ContinuousH1ZMod (p := (m : ℕ))
              (G := Gal(SeparableClosure E/E)) =>
            trEm (continuousH1CupProductLifted (p := (m : ℕ))
              (G := Gal(SeparableClosure E/E)) c₁ c₂))
          (hRed x) (hRed y)
        exact hArguments
      _ = _ := congrArg trEm hPullm.symm
  exact (congrArg l (hCupn x y)).trans
    (hTrace.trans (hCupm (reduceZModCharacter h x) (reduceZModCharacter h y)).symm)

/-- The already selected normalized trace and cup admit the same compatible-root
reduction. The fixed field, absolute-group equivalence and lower root trace are
retained, while the larger pairing, marked classes and square lift are unchanged. -/
theorem exists_openMarkedIntegralEvaluationPerfectCup_reduction_of_selected
    (m : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)) (d : ℕ) (hd : (n : ℕ) = d * (m : ℕ))
    (hOdd : Odd (n : ℕ)) (hOddm : Odd (m : ℕ))
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((n : ℕ) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (n : ℕ)) = ζ ^ (n : ℕ))
    (z : ContinuousH1ZMod (p := (n : ℕ) ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter (n : ℕ) U a ζ z) :
    let w := reduceZModCharacter (dvd_pow_self (n : ℕ) (by decide : (2 : ℕ) ≠ 0)) z
    let Hn := ContinuousH1ZMod (p := (n : ℕ)) (G := U)
    let Hm := ContinuousH1ZMod (p := (m : ℕ)) (G := U)
    ∀ (trn : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ))
      (bn : Hn →ₗ[ZMod (n : ℕ)] Hn →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ)) (ν : Hn),
      (∀ x y, bn x y = trn (continuousH1CupProductLifted (p := n) (G := U) x y)) →
      (∀ c : Hn, bn w c = c (Additive.ofMul a)) → ν (Additive.ofMul a) = 1 →
      let E : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField U.toSubgroup
      ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
        let _ : FiniteDimensional K E := hFinite
        let _ : TopologicalSpace E :=
          (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
        let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
        let _ : IsNonarchimedeanLocalField E :=
          finiteExtensionSpectralIsNonarchimedeanLocalField K E
        let _ : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
        let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
        let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
        ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE (n : ℕ)),
          (ζE : SeparableClosure K) = ζ ^ (n : ℕ) ∧
          let trEn : continuousCohomologyZModPLifted (n : ℕ) Gal(SeparableClosure E/E) 2 ≃+
              ZMod (n : ℕ) :=
            integralH2TraceAtPrimitiveRoot E n (Nat.cast_ne_zero.mpr n.pos.ne') hζE
          let trnActual : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ) :=
            (continuousCohomologyZModPLiftedLinearEquiv (p := n) A 2).toAddEquiv.trans trEn
          let hζm : IsPrimitiveRoot (ζE ^ d) (m : ℕ) := IsPrimitiveRoot.pow n.pos hζE hd
          let trEm : continuousCohomologyZModPLifted (m : ℕ) Gal(SeparableClosure E/E) 2 ≃+
              ZMod (m : ℕ) :=
            integralH2TraceAtPrimitiveRoot E m (Nat.cast_ne_zero.mpr m.pos.ne') hζm
          let trm : continuousCohomologyZModPLifted (m : ℕ) U 2 ≃+ ZMod (m : ℕ) :=
            (continuousCohomologyZModPLiftedLinearEquiv (p := m) A 2).toAddEquiv.trans trEm
          trn = trnActual ∧ integralBockstein n w = 0 ∧
          ∃ bm : Hm ≃ₗ[ZMod (m : ℕ)] (Hm →ₗ[ZMod (m : ℕ)] ZMod (m : ℕ)),
            (∀ x y, bm x y = trm (continuousH1CupProductLifted (p := m) (G := U) x y)) ∧
            (∀ c, bm c c = 0) ∧
            (∀ x y : Hn, ZMod.castHom h (ZMod (m : ℕ)) (bn x y) =
              bm (reduceZModCharacter h x) (reduceZModCharacter h y)) ∧
            bm (reduceZModCharacter h w) (reduceZModCharacter h ν) = 1 := by
  intro w Hn Hm trn bn ν hCupn hEval hνa E
  have actualCupSupplier := exists_openMarkedIntegralEvaluationPerfectCup_reduction
    (K := K) n m h d hd hOdd hOddm U a hζ hFixed z hz
  obtain ⟨hFinite, hFix, data⟩ := actualCupSupplier
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instTopology instVal instLocal instCommSemiring instClosureAlgebra A
  obtain ⟨ζE, hζE, hValue, data⟩ := data
  refine ⟨ζE, hζE, hValue, ?_⟩
  intro trEn trnActual hζm trEm trm
  obtain ⟨bnActual, bm, hCupnActual, _, hEvalActual, hBock, hCupm, hAltm, hRed⟩ := data
  have hων : bn w ν = 1 := (hEval ν).trans hνa
  have hωνActual : bnActual w ν = 1 := (hEvalActual ν).trans hνa
  obtain ⟨hTrn, hBn⟩ := scalarizedH1Cup_unique_of_marked (G := U) (n : ℕ)
    trn trnActual bn bnActual.toLinearMap hCupn hCupnActual ν w hων hωνActual
  have hReduction (x y : Hn) :
      ZMod.castHom h (ZMod (m : ℕ)) (bn x y) =
        bm (reduceZModCharacter h x) (reduceZModCharacter h y) :=
    (congrArg (fun b : Hn →ₗ[ZMod (n : ℕ)] Hn →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ) =>
      ZMod.castHom h (ZMod (m : ℕ)) (b x y)) hBn).trans (hRed x y)
  refine ⟨hTrn, hBock, bm, hCupm, hAltm, hReduction, ?_⟩
  exact (hReduction w ν).symm.trans
    ((congrArg (ZMod.castHom h (ZMod (m : ℕ))) hων).trans
      (map_one (ZMod.castHom h (ZMod (m : ℕ)))))

end Integral

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp Kp Ωp))

local instance (U : OpenSubgroup Gp) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

/-- At an odd prime the reduced marked character is the evaluation-dual generator of
the normalized perfect alternating cup, and lifts to the original prime-square character. -/
theorem exists_padic_openMarkedEvaluationPerfectCup (hp2 : p ≠ 2)
    (U : OpenSubgroup Gp) (a : U) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hFixed : ∀ g : U, (g : Gp) (ζ ^ p) = ζ ^ p)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter p U a ζ z) :
    let H := ContinuousH1ZMod (p := p) (G := U)
    let w := reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z
    ∃ (tr : continuousCohomologyZModPLifted p U 2 ≃+ ZMod p)
      (b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p)),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := U) x y)) ∧
      (∀ c, b c c = 0) ∧ (∀ c : H, b w c = c (Additive.ofMul a)) ∧
      modPBockstein p w = 0 := by
  intro H w
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, _, _, b, hb, ha, hEval, _⟩ :=
    exists_openMarkedIntegralEvaluationPerfectCup (K := Kp) ⟨p, hp.pos⟩
      (hp.odd_of_ne_two hp2) U a hζ hFixed z hz
  refine ⟨_, b, hb, ha, hEval, ?_⟩
  let : LocallyCompactSpace Gp := separableAbsoluteGalois_locallyCompact Kp
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact (exists_modPSquare_characterLift_iff_bockstein_eq_zero p w).mp ⟨z, fun _ => rfl⟩

end

end JannsenWingberg.Arithmetic
