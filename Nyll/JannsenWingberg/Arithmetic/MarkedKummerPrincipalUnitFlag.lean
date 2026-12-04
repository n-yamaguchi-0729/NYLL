/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedKummerPrincipalUnits
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticResidue
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
public import Mathlib.NumberTheory.Padics.ValuativeRel

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Basic
import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
import Nyll.JannsenWingberg.Arithmetic.PadicPowerClassCardinality
import Nyll.JannsenWingberg.Arithmetic.PadicCyclotomicDepth
import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Nyll.JannsenWingberg.Arithmetic.PadicRamificationIndex
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitCutoffLine
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitMidpointRanks
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassCup

/-! # The actual principal-unit flag in the supplied marked cup space

The fixed field, Kummer equivalence and trace are the caller's original values.
The cutoff line and midpoint ranks are supplied by the actual unit filtration.
-/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory LocalFieldTheory SchemeTheory ArithmeticTame
open ProCGroups.ProC
open scoped MonoidAlgebra ValuativeRel

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure Kp
local notation "Gp" => Gal(Ωp/Kp)
local notation "T" => TamePresentation.Carrier p
local notation "R" => ZMod p
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)

attribute [local instance] markedPrincipalUnitsAbsoluteIsTopologicalGroup
  markedPrincipalUnitsSubgroupIsTopologicalGroup

section PrincipalUnitFlagPowerClasses

attribute [local instance] powerClassZModModule

/-- The original finite p-adic field and normalized Kummer comparison give the
actual principal-unit cutoff, midpoint isotropy and exact interval ranks. The
already established first principal-unit hyperplane is used with the same
unramified character, cup pairing, trace and primitive root throughout. -/
theorem exists_principalUnitFlag_of_kummer (n : ℕ+) [Fact (n : ℕ).Prime]
    (hp2 : (n : ℕ) ≠ 2)
    (E : Type) [Field E] [CharZero E] [Algebra ℚ_[(n : ℕ)] E] [FiniteDimensional ℚ_[(n : ℕ)] E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[(n : ℕ)]) (ValuativeRel.valuation E)]
    [IsIntegralClosure 𝒪[E] 𝒪[ℚ_[(n : ℕ)]] E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Gal(SeparableClosure E/E) ≃ₜ* G)
    (ν : ContinuousH1ZMod (p := (n : ℕ)) (G := G)) (a : G)
    (hνa : ν (Additive.ofMul a) = 1)
    (tr : continuousCohomologyZModPLifted (n : ℕ) G 2 ≃+ (ZMod (n : ℕ)))
    (b : ContinuousH1ZMod (p := (n : ℕ)) (G := G) ≃ₗ[ZMod (n : ℕ)]
      Module.Dual (ZMod (n : ℕ)) (ContinuousH1ZMod (p := (n : ℕ)) (G := G)))
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted (p := (n : ℕ)) (G := G) x y))
    (halt : b.toLinearMap.IsAlt) :
    ∀ {ζE : E} (hζE : IsPrimitiveRoot ζE (n : ℕ))
      (eK : Additive (PowerClassGroup E n) ≃ₗ[ZMod (n : ℕ)]
        ContinuousH1ZMod (p := (n : ℕ)) (G := G)),
      (∀ x : Eˣ, primitiveKummerClassOfCharacter E (n : ℕ) hζE
        (continuousH1ZModRestriction (p := (n : ℕ))
          (ContinuousMonoidHom.toContinuousMonoidHom A)
          (eK (Additive.ofMul (powerClass E n x)))) =
        separableKummerH1Class E n
          (Nat.cast_ne_zero.mpr (Fact.out : (n : ℕ).Prime).ne_zero) x) →
      let V := fun i => AddSubgroup.toZModSubmodule (n : ℕ)
        ((fieldPrincipalUnits E i).map (powerClass E n)).toAddSubgroup
      (V 1).map eK.toLinearMap = (b.toLinearMap.flip ν).ker →
        ∃ k : ℕ, 0 < k ∧
          (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[ℚ_[(n : ℕ)]] = ((n : ℕ) - 1) * k ∧
          ((n : ℕ) : 𝒪[E]) ∈ (𝓂[E] : Ideal 𝒪[E]) ^ (((n : ℕ) - 1) * k) ∧
          (V ((n : ℕ) * k)).map eK.toLinearMap = (ZMod (n : ℕ)) ∙ ν ∧
          (∀ x y : V ((n : ℕ) * k / 2 + 1), b (eK x.val) (eK y.val) = 0) ∧
          Module.finrank (ZMod (n : ℕ)) (V 1 ⧸ (V ((n : ℕ) * k)).comap (V 1).subtype) =
            Module.finrank ℚ_[(n : ℕ)] E ∧
          2 * Module.finrank (ZMod (n : ℕ))
            (V ((n : ℕ) * k / 2 + 1) ⧸
              (V ((n : ℕ) * k)).comap (V ((n : ℕ) * k / 2 + 1)).subtype) =
            Module.finrank ℚ_[(n : ℕ)] E := by
  intro ζE hζE eK hKummer V hFirst
  let H := ContinuousH1ZMod (p := (n : ℕ)) (G := G)
  have hp : (n : ℕ).Prime := Fact.out
  have hζPow : IsPrimitiveRoot ζE ((n : ℕ) ^ 1) := by simpa only [pow_one] using hζE
  have hCardP : Nat.card (Additive (PowerClassGroup E n)) =
      (n : ℕ) ^ (Module.finrank ℚ_[(n : ℕ)] E + 2) := by
    change Nat.card (Eˣ ⧸ (powMonoidHom (n : ℕ) : Eˣ →* Eˣ).range) = _
    simpa only [pow_one] using card_padicFiniteExtension_primePowerClasses (n : ℕ) E 1 hζPow
  have hCard : Nat.card H = (n : ℕ) ^ (Module.finrank ℚ_[(n : ℕ)] E + 2) :=
    (Nat.card_congr eK.toEquiv).symm.trans hCardP
  let : Finite H := Nat.finite_of_card_ne_zero (by
    rw [hCard]
    exact pow_ne_zero _ hp.ne_zero)
  let : FiniteDimensional (ZMod (n : ℕ)) H := Module.Finite.of_finite
  have hCount := Module.natCard_eq_pow_finrank (K := (ZMod (n : ℕ))) (V := H)
  rw [Nat.card_zmod] at hCount
  have hFull : Module.finrank (ZMod (n : ℕ)) H = Module.finrank ℚ_[(n : ℕ)] E + 2 :=
    Nat.pow_right_injective hp.two_le (hCount.symm.trans hCard)
  have hν : ν ≠ 0 := by
    intro hz
    have heval := congrArg (fun c : H => c (Additive.ofMul a)) hz
    exact one_ne_zero (hνa.symm.trans heval)
  let ΓE := Gal(SeparableClosure E/E)
  let f : ΓE →ₜ* G := A
  let r := continuousH1ZModRestriction (p := (n : ℕ)) f
  let e₂ := continuousCohomologyZModPLiftedLinearEquiv (p := (n : ℕ)) A 2
  have hCup (x y : H)
      (hz : continuousH1CupProductLifted (p := (n : ℕ)) (G := ΓE) (r x) (r y) = 0) :
      b x y = 0 := by
    have hm : e₂ (continuousH1CupProductLifted (p := (n : ℕ)) (G := G) x y) = 0 :=
      (continuousCohomologyZModPMapLifted_continuousH1Cup (p := (n : ℕ)) f x y).trans hz
    have hZero := e₂.injective (hm.trans (map_zero e₂).symm)
    rw [hb, hZero, map_zero]
  obtain ⟨k, hk, he, hPrime, hCut⟩ := exists_padicCyclotomicDepth (n : ℕ) E hζE
  have hCutoff := map_padicPrincipalUnitPowerClass_cutoff_eq_span_of_cup E n hp2 hk he
    hζE b halt ν hν r hCup hFull eK hKummer hFirst
  let : CharP 𝓀[E] (n : ℕ) := charP_residue_of_padicValuationExtension (n : ℕ) E
  obtain ⟨hRank, _⟩ := finrank_padicPrincipalUnitPowerClass_midpoint E n hp2 hk he hPrime
  obtain ⟨_, hMid⟩ := finrank_principalUnitPowerClass_midpoint ℚ_[(n : ℕ)] E n hp hp2 hk
    (Nat.cast_ne_zero.mpr hp.ne_zero) hPrime
  refine ⟨k, hk, he, hPrime, hCutoff, ?_, hRank, hMid.trans hRank⟩
  intro x y
  apply hCup
  have hRes := (residueCharacteristic_localIntegerValuation_padicExtension (n : ℕ) E).symm
  have hPos : 1 ≤ (n : ℕ) * k / 2 + 1 := by omega
  have hDepth : (n : ℕ) * (DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
      (localIntegerValuation E) / ((n : ℕ) - 1)) + 1 ≤
        ((n : ℕ) * k / 2 + 1) + ((n : ℕ) * k / 2 + 1) := by
    rw [hCut]
    omega
  exact cup_eq_zero_of_principalUnitPowerClasses hp2 hζE hRes hPos hPos hDepth
    (fun z => r (eK z)) hKummer x.val y.val x.property y.property

end PrincipalUnitFlagPowerClasses

/-- On the same arithmetic Kummer comparison and cup trace, the cutoff is the unramified
line and the midpoint is isotropic with exactly half the principal-unit interval rank.
The ramification depth and the full character dimension are proved from the fixed field. -/
theorem exists_padic_markedKummerPrincipalUnitFlag (hp2 : p ≠ 2)
    (Q : Ideal N) [Q.IsMaximal] (eT : T ≃ₜ* PadicTameQuotient p Q)
    (hDegree : (padicTameDegree p Q).comp (ContinuousMonoidHom.toContinuousMonoidHom eT) =
      TamePresentation.degree p)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) :
    ∀ (ν : (ContinuousH1ZMod (p := p) (G := ((markedPreimage
      ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
      J).toOpenSubgroup)))) (a : ((markedPreimage ((ContinuousMonoidHom.toContinuousMonoidHom
      eT.symm).comp (padicTameProjection p Q)) J).toOpenSubgroup)), ν (Additive.ofMul a) = 1 →
      (∀ g : ((markedPreimage ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (padicTameProjection p Q)) J).toOpenSubgroup), (g : Gp) ∈ padicWildSubgroup p Q → ν
        (Additive.ofMul g) = 0) →
      ∀ (tr : continuousCohomologyZModPLifted p ((markedPreimage
        ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
        J).toOpenSubgroup) 2 ≃+ R)
        (b : (ContinuousH1ZMod (p := p) (G := ((markedPreimage
          ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
          J).toOpenSubgroup))) ≃ₗ[R] Module.Dual R (ContinuousH1ZMod (p := p) (G := ((markedPreimage
          ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
          J).toOpenSubgroup)))),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := ((markedPreimage
          ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
          J).toOpenSubgroup)) x y)) →
        b.toLinearMap.IsAlt →
        let E := IntermediateField.fixedField ((markedPreimage
          ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
          J).toOpenSubgroup).toSubgroup
        ∀ (hFinite : FiniteDimensional Kp E) (hFix : E.fixingSubgroup = ((markedPreimage
          ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
          J).toOpenSubgroup).toSubgroup),
          letI : FiniteDimensional Kp E := hFinite
          letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
          letI : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
          letI : IsNonarchimedeanLocalField E :=
            finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
          letI : Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
            finiteExtensionSpectralValuation_hasExtension Kp E
          letI : Algebra E (SeparableClosure E) :=
            (separableClosure E (AlgebraicClosure E)).algebra
          let A := fixedFieldAbsoluteEquiv Kp ((markedPreimage
            ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q))
            J).toOpenSubgroup) E hFix
          let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
          letI : Module (ZMod p) (Additive (PowerClassGroup E n)) :=
            powerClassZModModule E n
          ∀ {ζE : E} (hζE : IsPrimitiveRoot ζE p)
            (eK : Additive (PowerClassGroup E n) ≃ₗ[R] (ContinuousH1ZMod (p := p) (G :=
              ((markedPreimage ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
              (padicTameProjection p Q)) J).toOpenSubgroup)))),
            (∀ x : Eˣ, primitiveKummerClassOfCharacter E p hζE
              (continuousH1ZModRestriction (p := p)
                (ContinuousMonoidHom.toContinuousMonoidHom A)
                (eK (Additive.ofMul (powerClass E n x)))) =
              separableKummerH1Class E n
                (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x) →
            let V := fun i => AddSubgroup.toZModSubmodule p
              ((fieldPrincipalUnits E i).map (powerClass E n)).toAddSubgroup
            (V 1).map eK.toLinearMap = (b.toLinearMap.flip ν).ker ∧
              ∃ k : ℕ, 0 < k ∧
                (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] = (p - 1) * k ∧
                (V (p * k)).map eK.toLinearMap = R ∙ ν ∧
                (∀ x y : V (p * k / 2 + 1), b (eK x.val) (eK y.val) = 0) ∧
                Module.finrank R (V 1 ⧸ (V (p * k)).comap (V 1).subtype) =
                  Module.finrank Kp E ∧
                2 * Module.finrank R
                  (V (p * k / 2 + 1) ⧸ (V (p * k)).comap (V (p * k / 2 + 1)).subtype) =
                  Module.finrank Kp E := by
  intro ν a hνa hνWild tr b hb halt E hFinite hFix A n ζE hζE eK hKummer V
  let : FiniteDimensional Kp E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
  let actualExtension : Valuation.HasExtension
      (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension Kp E
  let actualClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] E :=
    localCompleteDVF_integerRing_isIntegralClosure Kp E
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
  have hFirst := map_padic_markedKummerPrincipalUnits_eq_cupHyperplane p Q eT hDegree s hs J
    ν a hνa hνWild tr b hb halt hFinite hFix hζE eK hKummer
  let : Fact (n : ℕ).Prime := (inferInstance : Fact p.Prime)
  let actualAlgebra : Algebra ℚ_[p] E := inferInstance
  let sharedAlgebra : Algebra ℚ_[(n : ℕ)] E := actualAlgebra
  refine ⟨hFirst, ?_⟩
  have actualFlag := @exists_principalUnitFlag_of_kummer n (inferInstance) hp2 E
    (inferInstance) (inferInstance) sharedAlgebra hFinite
    (inferInstance) (inferInstance) (inferInstance) actualExtension actualClosure
    _ (inferInstance) (inferInstance) (inferInstance) A ν a hνa tr b hb halt
    ζE hζE eK hKummer hFirst
  obtain ⟨k, hk, he, _, hCut, hMid, hRank, hMidDim⟩ := actualFlag
  exact ⟨k, hk, he, hCut, hMid, hRank, hMidDim⟩

end JannsenWingberg.Arithmetic
