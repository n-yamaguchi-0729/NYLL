/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.JannsenWingberg.Arithmetic.MarkedKummerPrincipalUnits
public import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicRepresentation
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Nyll.JannsenWingberg.Arithmetic.PadicFixedFieldTame
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitIntervalProjectivity
import Nyll.JannsenWingberg.FiniteAlgebra.ProjectivityTransport
import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationQuotients
import Nyll.JannsenWingberg.FiniteAlgebra.ScalarTwistedQuotient
import Nyll.JannsenWingberg.Arithmetic.MarkedKummerPrincipalUnitFlag
import Nyll.JannsenWingberg.Arithmetic.PadicRamificationIndex
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedPlaneHyperbolic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Function.Basic

/-! # The original principal-unit interval in the marked character action

This transports the actual unit-filtration interval using the caller's retained
Kummer equivalence and its scalar-action formula. Tameness is derived from the
original wild subgroup fixing the same finite field.
-/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTower.ProP
open LocalFieldTheory SchemeTheory ArithmeticTame
open ProCGroups.ProC
open scoped MonoidAlgebra ValuativeRel

attribute [local instance] continuousH1ZModModule

universe u v w

/-- The retained regular coordinates have the scalar dimension of the same finite
Galois tower, computed from its original coefficient module and Galois marking. -/
private theorem finrank_eq_towerDegree_of_regularCoordinates
    (R K0 K E Δ M : Type) [Field R] [Field K0] [Field K] [Field E]
    [baseAlgebra : Algebra K0 K] [Algebra K E] [towerAlgebra : Algebra K0 E]
    [IsScalarTower K0 K E] [FiniteDimensional K E] [IsGalois K E]
    [Group Δ] [AddCommGroup M] [Module R M]
    (eRegular : M ≃ₗ[R] (Fin (@Module.finrank K0 K _ _ baseAlgebra.toModule) →₀ R[Δ]))
    (gE : Δ ≃* Gal(E/K)) : Module.finrank R M = Module.finrank K0 E := by
  let mult := @Module.finrank K0 K _ _ baseAlgebra.toModule
  have hCard : Nat.card Δ = Module.finrank K E :=
    (Nat.card_congr gE.toEquiv).trans (IsGalois.card_aut_eq_finrank K E)
  have hDegreeE : Module.finrank K0 E = mult * Nat.card Δ :=
    (Module.finrank_mul_finrank K0 K E).symm.trans
      (congrArg (mult * ·) hCard.symm)
  have hGroupRank : Module.finrank R R[Δ] = Nat.card Δ :=
    Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis Δ R)
  have hRegRank := eRegular.finrank_eq
  change Module.finrank R M = Module.finrank R (Fin mult →₀ R[Δ]) at hRegRank
  have hRegRank := hRegRank.trans
    ((Module.finrank_finsupp R R[Δ] (ι := Fin mult)).trans
      (congrArg (· * Module.finrank R R[Δ]) (Fintype.card_fin mult)))
  exact hRegRank.trans ((congrArg (mult * ·) hGroupRank).trans hDegreeE.symm)

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure Kp
local notation "Gp" => Gal(Ωp/Kp)
local notation "T" => TamePresentation.Carrier p
local notation "R" => ZMod p
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)

attribute [local instance] markedPrincipalUnitsAbsoluteIsTopologicalGroup
  markedPrincipalUnitsSubgroupIsTopologicalGroup

private theorem exists_principalUnitInterval_transport (n : ℕ+)
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    {Δ : Type v} [Group Δ] [Finite Δ]
    {H : Type w} [AddCommGroup H] [Module (ZMod (n : ℕ)) H]
    (ρ : Representation (ZMod (n : ℕ)) Δ H) (gE : Δ ≃* Gal(L/K))
    (χ : Δ →* (ZMod (n : ℕ))ˣ) (a c : ℕ) :
    let _ : Module (ZMod (n : ℕ)) (Additive (PowerClassGroup L n)) := powerClassZModModule L n
    let V := fun i => AddSubgroup.toZModSubmodule (n : ℕ)
      ((fieldPrincipalUnits L i).map (powerClass L n)).toAddSubgroup
    ∀ (eK : Additive (PowerClassGroup L n) ≃ₗ[ZMod (n : ℕ)] H),
      (∀ δ x, eK (powerClassRepresentation K L n (gE δ) x) =
        (χ δ : ZMod (n : ℕ)) • ρ δ (eK x)) →
      (let S := fun i => (principalUnitPowerClassSubrepresentation K L n i).asSubmodule
       Module.Projective (ZMod (n : ℕ))[Gal(L/K)] (S a ⧸ (S c).comap (S a).subtype)) →
      ∃ (P C : Subrepresentation ρ) (D : Subrepresentation P.toRepresentation),
        P.toSubmodule = (V a).map eK.toLinearMap ∧
        C.toSubmodule = (V c).map eK.toLinearMap ∧
        D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype ∧
        Module.Projective (ZMod (n : ℕ))[Δ] D.quotient.asModule ∧
        Nonempty ((V a ⧸ (V c).comap (V a).subtype) ≃ₗ[ZMod (n : ℕ)]
            (P.toSubmodule ⧸ D.toSubmodule)) ∧
          Module.finrank (ZMod (n : ℕ)) (V a ⧸ (V c).comap (V a).subtype) =
            Module.finrank (ZMod (n : ℕ)) (P.toSubmodule ⧸ D.toSubmodule) := by
  intro instPower V eK hAction hInterval
  let ρBase : Representation (ZMod (n : ℕ)) Gal(L/K) (Additive (PowerClassGroup L n)) :=
    powerClassRepresentation K L n
  let P₀ : Subrepresentation ρBase := principalUnitPowerClassSubrepresentation K L n a
  let C₀ : Subrepresentation ρBase := principalUnitPowerClassSubrepresentation K L n c
  let D₀ : Subrepresentation P₀.toRepresentation :=
    ⟨C₀.toSubmodule.comap P₀.toSubmodule.subtype,
      fun δ _ hx => C₀.apply_mem_toSubmodule δ hx⟩
  let e₀ := Subrepresentation.comapQuotientAsModuleEquiv P₀ C₀ D₀ rfl
  let : Module.Projective (ZMod (n : ℕ))[Gal(L/K)] D₀.quotient.asModule :=
    @Module.Projective.of_equiv (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
      e₀ hInterval
  let ρK := ρBase.comp gE.toMonoidHom
  let P₁ : Subrepresentation ρK :=
    ⟨P₀.toSubmodule, fun δ _ hx => P₀.apply_mem_toSubmodule (gE δ) hx⟩
  let C₁ : Subrepresentation ρK :=
    ⟨C₀.toSubmodule, fun δ _ hx => C₀.apply_mem_toSubmodule (gE δ) hx⟩
  let D₁ : Subrepresentation P₁.toRepresentation :=
    ⟨C₁.toSubmodule.comap P₁.toSubmodule.subtype,
      fun δ _ hx => C₁.apply_mem_toSubmodule δ hx⟩
  let : Module.Projective (ZMod (n : ℕ))[Δ] D₁.quotient.asModule :=
    JannsenWingberg.projective_pullback_of_mulEquiv D₀.quotient gE
  obtain ⟨P, C, D, hP, hC, hD, eQ, heQ⟩ :=
    Subrepresentation.exists_scalarTwistedQuotientEquiv ρK ρ χ eK hAction P₁ C₁ D₁ rfl
  have hProjective : Module.Projective (ZMod (n : ℕ))[Δ] D.quotient.asModule :=
    JannsenWingberg.projective_of_scalar_twisted_equiv D₁.quotient D.quotient χ eQ heQ
  exact ⟨P, C, D, hP, hC, hD, hProjective, ⟨eQ⟩, eQ.finrank_eq⟩

/-- The actual Kummer scalar twist transports a positive principal-unit interval to a
projective interval in the arithmetic section action. Tameness is proved from the original
wild subgroup fixing this field, and the returned quotient uses the same Kummer map. -/
theorem exists_padic_markedKummerInterval
    (Q : Ideal N) [Q.IsMaximal] (eT : T ≃ₜ* PadicTameQuotient p Q)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q)
    let U := (markedPreimage π J).toOpenSubgroup
    let E := IntermediateField.fixedField U.toSubgroup
    ∀ (hFinite : FiniteDimensional Kp E) (_ : E.fixingSubgroup = U.toSubgroup),
      let : FiniteDimensional Kp E := hFinite
      let : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
      let : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
      let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
      let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
      let : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
      let Δ := T ⧸ J.toSubgroup
      let H := ContinuousH1ZMod (p := p) (G := U)
      let ρ := sectionConjugationH1 p π s hs J.toSubgroup
      let V := fun i => AddSubgroup.toZModSubmodule p
        ((fieldPrincipalUnits E i).map (powerClass E n)).toAddSubgroup
      ∀ (gE : Δ ≃* Gal(E/Kp)) (χ : Δ →* Rˣ)
        (eK : Additive (PowerClassGroup E n) ≃ₗ[R] H),
        (∀ δ x, eK (powerClassRepresentation Kp E n (gE δ) x) = (χ δ : R) • ρ δ (eK x)) →
        ∀ {a k : ℕ}, 1 ≤ a → a ≤ p * k →
          (p : 𝒪[E]) ∈ (𝓂[E] ^ ((p - 1) * k) : Ideal 𝒪[E]) →
          ∃ (P C : Subrepresentation ρ) (D : Subrepresentation P.toRepresentation),
            P.toSubmodule = (V a).map eK.toLinearMap ∧
            C.toSubmodule = (V (p * k)).map eK.toLinearMap ∧
            D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype ∧
            Module.Projective R[Δ] D.quotient.asModule ∧
            Nonempty ((V a ⧸ (V (p * k)).comap (V a).subtype) ≃ₗ[R]
                (P.toSubmodule ⧸ D.toSubmodule)) ∧
              Module.finrank R (V a ⧸ (V (p * k)).comap (V a).subtype) =
                Module.finrank R (P.toSubmodule ⧸ D.toSubmodule) := by
  intro π U E hFinite hFix instFinite instNorm instVal instLocal n instPower Δ H ρ V
    gE χ eK hAction a k ha hak hPrime
  let : U.toSubgroup.Normal := (markedPreimage π J).isNormal'
  let : IsGalois Kp E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let : Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension Kp E
  let hClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] E :=
    localCompleteDVF_integerRing_isIntegralClosure Kp E
  let : CharP 𝓀[E] p := charP_residue_of_padicValuationExtension p E
  let : Finite Δ := ProCGroups.ProC.OpenNormalSubgroup.quotientFinite J
  have hp : p.Prime := Fact.out
  have hWild : padicWildSubgroup p Q ≤ E.fixingSubgroup := by
    rw [hFix]
    intro g hg
    change eT.symm (padicTameProjection p Q g) ∈ J.toSubgroup
    rw [show padicTameProjection p Q g = 1 from (QuotientGroup.eq_one_iff g).mpr hg, map_one]
    exact J.toSubgroup.one_mem
  let F : FiniteGaloisIntermediateField Kp Ωp :=
    { toIntermediateField := E, finiteDimensional := hFinite, isGalois := inferInstance }
  have hTame : ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] :=
    padicFiniteStage_ramificationIdx_not_dvd p Q F (hClosure := hClosure) hWild
  let : Module (ZMod (n : ℕ)) (Additive (PowerClassGroup E n)) := instPower
  have hInterval := principalUnitPowerClass_interval_projective Kp E n ha hak hp hPrime hTame
  let actualHModule : Module R H := continuousH1ZModModule (p := p) (G := U)
  let sharedHModule : Module (ZMod (n : ℕ)) H := actualHModule
  have hTransport := @exists_principalUnitInterval_transport n Kp E
    _ _ _ _ _ _ _ Δ _ _ H _ sharedHModule ρ gE χ a (p * k) eK hAction hInterval
  exact hTransport

/-- For the original finite p-adic base, the same marked Kummer equivalence
transports its actual principal-unit interval to a projective interval. The
fixed field remains the original tame preimage, and its tameness is derived
from the literal original wild subgroup. -/
theorem exists_padicFiniteExtension_markedKummerInterval
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [QK.IsMaximal]
    (q : ℕ) :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let TK := LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK
    ∀ (eT : TamePresentation.Carrier q ≃ₜ* TK)
      (s : TamePresentation.Carrier q →ₜ* Gal(SeparableClosure K/K)),
      let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
      ∀ (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
        (J : OpenNormalSubgroup (TamePresentation.Carrier q)),
        let U := (markedPreimage π J).toOpenSubgroup
        let E := IntermediateField.fixedField U.toSubgroup
        ∀ (hFinite : FiniteDimensional K E) (_hFix : E.fixingSubgroup = U.toSubgroup),
          let _ : FiniteDimensional K E := hFinite
          let _ : TopologicalSpace E :=
            (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
          let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
          let _ : IsNonarchimedeanLocalField E :=
            finiteExtensionSpectralIsNonarchimedeanLocalField K E
          let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
          let _ : Module R (Additive (PowerClassGroup E n)) := powerClassZModModule E n
          let Δ := TamePresentation.Carrier q ⧸ J.toSubgroup
          let H := ContinuousH1ZMod (p := p) (G := U)
          let ρ := sectionConjugationH1 p π s hs J.toSubgroup
          let V := fun i => AddSubgroup.toZModSubmodule p
            ((fieldPrincipalUnits E i).map (powerClass E n)).toAddSubgroup
          ∀ (gE : Δ ≃* Gal(E/K)) (χ : Δ →* Rˣ)
            (eK : Additive (PowerClassGroup E n) ≃ₗ[R] H),
            (∀ δ x, eK (powerClassRepresentation K E n (gE δ) x) =
              (χ δ : R) • ρ δ (eK x)) →
            ∀ {a k : ℕ}, 1 ≤ a → a ≤ p * k →
              (p : 𝒪[E]) ∈ (𝓂[E] ^ ((p - 1) * k) : Ideal 𝒪[E]) →
              ∃ (P C : Subrepresentation ρ) (D : Subrepresentation P.toRepresentation),
                P.toSubmodule = (V a).map eK.toLinearMap ∧
                C.toSubmodule = (V (p * k)).map eK.toLinearMap ∧
                D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype ∧
                Module.Projective R[Δ] D.quotient.asModule ∧
                Nonempty ((V a ⧸ (V (p * k)).comap (V a).subtype) ≃ₗ[R]
                    (P.toSubmodule ⧸ D.toSubmodule)) ∧
                  Module.finrank R (V a ⧸ (V (p * k)).comap (V a).subtype) =
                    Module.finrank R (P.toSubmodule ⧸ D.toSubmodule) := by
  intro instLocal TK eT s π hs J U E hFinite hFix instFinite instTopology instVal instLocalE
    n instPower Δ H ρ V gE χ eK hAction a k ha hak hPrime
  let : U.toSubgroup.Normal := (markedPreimage π J).isNormal'
  let : IsGalois K E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E := localCompleteDVF_integerRing_isIntegralClosure K E
  have : CharP 𝓀[E] p := by
    let : CharP 𝓀[K] p := charP_residue_of_padicValuationExtension p K
    exact charP_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[E]).injective p
  let : Finite Δ := ProCGroups.ProC.OpenNormalSubgroup.quotientFinite J
  have hWild : LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK ≤ E.fixingSubgroup := by
    rw [hFix]
    intro g hg
    change eT.symm (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK g) ∈ J.toSubgroup
    rw [show LocalTame.projection 𝒪[K] K (SeparableClosure K) QK g = 1 from
      (QuotientGroup.eq_one_iff g).mpr hg, map_one]
    exact J.toSubgroup.one_mem
  let F : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    { toIntermediateField := E, finiteDimensional := hFinite, isGalois := inferInstance }
  have hTame : ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] :=
    padicFiniteExtensionStage_ramificationIdx_not_dvd p K QK F hWild
  have hInterval := principalUnitPowerClass_interval_projective K E n ha hak
    (Fact.out : p.Prime) hPrime hTame
  let actualHModule : Module R H := continuousH1ZModModule (p := p) (G := U)
  let sharedHModule : Module (ZMod (n : ℕ)) H := actualHModule
  have hTransport := @exists_principalUnitInterval_transport n K E
    _ _ _ _ _ _ _ Δ _ _ H _ sharedHModule ρ gE χ a (p * k) eK hAction hInterval
  exact hTransport

open ClassFieldTheory.Brauer ClassFieldTower.Cohomology KummerTheory

/-- The actual principal-unit midpoint is a projective Lagrangian in the
supplied residual regular complement. Its hyperbolic chart uses the original
fixed field, Kummer map, perfect cup, marked-plane chart and regular coordinates.
The dimension is computed from those same regular coordinates and the actual
finite Galois quotient, without choosing another complement or pairing. -/
theorem exists_padicFiniteExtension_markedKummerHyperbolicComplement (hp2 : p ≠ 2)
    (K : Type) [kField : Field K] [kAlgebra : Algebra ℚ_[p] K]
    [kFinite : FiniteDimensional ℚ_[p] K]
    [kValuation : ValuativeRel K] [kTopology : TopologicalSpace K]
    [kLocal : IsNonarchimedeanLocalField K]
    [kExtension : Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [qMaximal : QK.IsMaximal] :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let TK := LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK
    ∀ (eT : TamePresentation.Carrier (p ^ f) ≃ₜ* TK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      ∀ (s : TamePresentation.Carrier (p ^ f) →ₜ* Gal(SeparableClosure K/K)),
        let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
          (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
        ∀ (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier (p ^ f)))
          (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f))),
          let U := (markedPreimage π J).toOpenSubgroup
          let H := ContinuousH1ZMod (p := p) (G := U)
          ∀ (ν : H) (a : U), ν (Additive.ofMul a) = 1 →
            (∀ g : U, (g : Gal(SeparableClosure K/K)) ∈
              LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK →
                ν (Additive.ofMul g) = 0) →
            ∀ (tr : continuousCohomologyZModPLifted p U 2 ≃+ R)
              (b : H ≃ₗ[R] Module.Dual R H),
              (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := U) x y)) →
              b.toLinearMap.IsAlt →
              let E := IntermediateField.fixedField U.toSubgroup
              ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
                let _ : FiniteDimensional K E := hFinite
                let _ : TopologicalSpace E :=
                  (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
                let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
                let _ : IsNonarchimedeanLocalField E :=
                  finiteExtensionSpectralIsNonarchimedeanLocalField K E
                let _ : Valuation.HasExtension
                    (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
                  finiteExtensionSpectralValuation_hasExtension K E
                let _ : Valuation.HasExtension
                    (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
                  ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
                    (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)
                    (ValuativeRel.valuation E)
                let _ : Algebra E (SeparableClosure E) :=
                  (separableClosure E (AlgebraicClosure E)).algebra
                let A := fixedFieldAbsoluteEquiv K U E hFix
                let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
                let _ : Module R (Additive (PowerClassGroup E n)) := powerClassZModModule E n
                ∀ {ζE : E} (hζE : IsPrimitiveRoot ζE p)
                  (eK : Additive (PowerClassGroup E n) ≃ₗ[R] H),
                  (∀ x : Eˣ, primitiveKummerClassOfCharacter E p hζE
                    (continuousH1ZModRestriction (p := p)
                      (ContinuousMonoidHom.toContinuousMonoidHom A)
                      (eK (Additive.ofMul (powerClass E n x)))) =
                    separableKummerH1Class E n
                      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x) →
                  let V := fun i => AddSubgroup.toZModSubmodule p
                    ((fieldPrincipalUnits E i).map (powerClass E n)).toAddSubgroup
                  let Δ := TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup
                  let ρ := sectionConjugationH1 p π s hs J.toSubgroup
                  let mult := @Module.finrank Kp K _ _ kAlgebra.toModule
                  ∀ (χ : Δ →* Rˣ) (τ : Representation R Δ R),
                    (∀ δ c, τ δ c = (↑((χ δ)⁻¹) : R) * c) →
                    (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χ δ)⁻¹) : R) * b x y) →
                    ∀ (w : H) (S : Subrepresentation ρ)
                      (eReduced : (((Representation.trivial R Δ R).prod τ).prod
                        S.toRepresentation).Equiv ρ)
                      (_ : S.toRepresentation.Equiv
                        (Representation.free R Δ (Fin mult))),
                      (∀ x : (R × R) × S.toSubmodule,
                        let sx : H := x.2.val
                        eReduced x = x.1.1 • ν + x.1.2 • w + sx) →
                      (∀ x y : (R × R) × S.toSubmodule,
                        b (eReduced x) (eReduced y) =
                          x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val) →
                      ∀ (gE : Δ ≃* Gal(E/K)),
                        (∀ δ x, eK (powerClassRepresentation K E n (gE δ) x) =
                          (χ δ : R) • ρ δ (eK x)) →
                        ∃ k : ℕ, 0 < k ∧
                          (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] = (p - 1) * k ∧
                          ∃ (P C : Subrepresentation ρ) (D : Subrepresentation P.toRepresentation),
                            P.toSubmodule = (V (p * k / 2 + 1)).map eK.toLinearMap ∧
                            C.toSubmodule = (V (p * k)).map eK.toLinearMap ∧
                            D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype ∧
                            Module.Projective R[Δ] D.quotient.asModule ∧
                            ∃ e : (Representation.hyperbolic τ D.quotient).Equiv S.toRepresentation,
                              ∀ x y, b (e x).val (e y).val = Representation.hyperbolicForm x y := by
  intro instCharZero instLocal instResidue f TK eT hDegree s π hs J U H
    ν a hνa hνWild tr b hb halt E hFinite hFix instFinite instTopology instVal instLocalE
    instExt instExtQp instAlgebra A n instPower ζE hζE eK hKummer V Δ ρ mult
    χ τ hτ hCov w S eReduced eResidual hChart hForm gE hAction
  have hp : p.Prime := Fact.out
  let : U.toSubgroup.Normal := (markedPreimage π J).isNormal'
  let : IsGalois K E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let actualFinite : FiniteDimensional Kp E := FiniteDimensional.trans Kp K E
  let : Finite Δ := ProCGroups.ProC.OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  let : Finite R[Δ] := Finite.of_injective (fun f : R[Δ] => (f.coeff : Δ → R))
    (fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.ext (congrFun h)))
  let : Finite (Fin mult →₀ R[Δ]) :=
    Finite.of_injective (fun z : Fin mult →₀ R[Δ] => (z : Fin mult → R[Δ]))
      (fun _ _ h => Finsupp.ext (congrFun h))
  let : Finite S.toSubmodule :=
    Finite.of_equiv (Fin mult →₀ R[Δ]) eResidual.symm.toLinearEquiv.toEquiv
  with_reducible
    have hFirstBase :=
      @map_padicFiniteExtension_markedKummerPrincipalUnits_eq_cupHyperplane
        p (inferInstance : Fact p.Prime) K kField kAlgebra kFinite kValuation kTopology
        kLocal kExtension QK qMaximal
  with_reducible
    have hFirstTame :=
      @hFirstBase eT hDegree s hs J
  with_reducible
    have hFirstCup :=
      @hFirstTame ν a hνa hνWild tr b hb halt
  with_reducible
    have hFirstField :=
      @hFirstCup hFinite hFix
  with_reducible
    have hFirstRoot :=
      @hFirstField ζE hζE
  with_reducible
    have hFirstMap :=
      @hFirstRoot eK
  have hFirst : (V 1).map eK.toLinearMap = (b.toLinearMap.flip ν).ker := by
    with_reducible
      apply @hFirstMap
      apply hKummer
  let actualClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] E :=
    localCompleteDVF_integerRing_isIntegralClosure Kp E
  let : Fact (n : ℕ).Prime := (inferInstance : Fact p.Prime)
  let actualAlgebra : Algebra Kp E := inferInstance
  let sharedAlgebra : Algebra ℚ_[(n : ℕ)] E := actualAlgebra
  have actualFlagSupplier := @exists_principalUnitFlag_of_kummer n (inferInstance) hp2 E
    (inferInstance : Field E) (inferInstance : CharZero E) sharedAlgebra actualFinite
    instVal instTopology instLocalE instExtQp actualClosure
    U (inferInstance : Group U) (inferInstance : TopologicalSpace U)
    (inferInstance : IsTopologicalGroup U) A ν a hνa tr b hb halt
    ζE hζE eK hKummer hFirst
  obtain ⟨k, hk, he, hPrime, hCut, hMid, _, hMidDim⟩ := actualFlagSupplier
  have haMid : 1 ≤ p * k / 2 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hMidLe : p * k / 2 + 1 ≤ p * k :=
    Nat.succ_le_of_lt (Nat.div_lt_self (Nat.mul_pos hp.pos hk) (by decide : 1 < 2))
  have actualIntervalSupplier := @exists_padicFiniteExtension_markedKummerInterval
    p (inferInstance : Fact p.Prime) K kField kValuation kTopology kLocal kAlgebra
    kExtension QK qMaximal (p ^ f) eT s hs J hFinite hFix gE χ eK hAction
    (a := p * k / 2 + 1) (k := k) haMid hMidLe hPrime
  obtain ⟨P, C, D, hP, hC, hD, hProjective, _, hRankTransport⟩ := actualIntervalSupplier
  let : Module.Projective R[Δ] D.quotient.asModule := hProjective
  have hVanti : Antitone V := by
    intro i j hij x hx
    change x.toMul ∈ (fieldPrincipalUnits E j).map (powerClass E n) at hx
    change x.toMul ∈ (fieldPrincipalUnits E i).map (powerClass E n)
    exact Subgroup.map_mono (Subgroup.map_mono (principalUnits_antitone E hij)) hx
  have hPLe : P.toSubmodule ≤ (b.toLinearMap.flip ν).ker := by
    have hMap : (V (p * k / 2 + 1)).map eK.toLinearMap ≤ (V 1).map eK.toLinearMap :=
      Submodule.map_mono (hVanti haMid)
    exact hP.le.trans (hMap.trans hFirst.le)
  have hMidMap : ∀ x y : (V (p * k / 2 + 1)).map eK.toLinearMap,
      b x.val y.val = 0 :=
    (Function.Surjective.forall₂
      (LinearMap.submoduleMap_surjective eK.toLinearMap (V (p * k / 2 + 1)))
      (p := fun x y : (V (p * k / 2 + 1)).map eK.toLinearMap =>
        b x.val y.val = 0)).mpr hMid
  have hIso (x y : P.toSubmodule) : b x.val y.val = 0 :=
    hMidMap ⟨x.val, hP.le x.property⟩ ⟨y.val, hP.le y.property⟩
  have hSdim : Module.finrank R S.toSubmodule = Module.finrank Kp E :=
    finrank_eq_towerDegree_of_regularCoordinates R Kp K E Δ S.toSubmodule
      (baseAlgebra := kAlgebra) (towerAlgebra := actualAlgebra)
      eResidual.toLinearEquiv gE
  have hDim : Module.finrank R S.toSubmodule =
      2 * Module.finrank R (P.toSubmodule ⧸ D.toSubmodule) :=
    hSdim.trans (hMidDim.symm.trans (congrArg (2 * ·) hRankTransport))
  have hTwo : (2 : R) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one)
  let η : Δ →* Rˣ := invMonoidHom.comp χ
  have actualHyperbolicSupplier := Representation.exists_hyperbolic_isometry_of_markedPlane_interval
    ρ τ η hτ hTwo b halt hCov ν w S P C eReduced hChart hForm
    (hC.trans hCut) hPLe hIso D hD hDim
  obtain ⟨e, heForm⟩ := actualHyperbolicSupplier
  exact ⟨k, hk, he, P, C, D, hP, hC, hD, hProjective, e, heForm⟩

end JannsenWingberg.Arithmetic
