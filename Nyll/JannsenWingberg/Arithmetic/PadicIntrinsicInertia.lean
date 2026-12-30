/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticResidue
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.LocalResidueDatum
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicExtensionUniqueness
import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange

/-! # Comparison of the p-adic normalization inertia and intrinsic residue degree -/

public section

noncomputable section

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.DiscreteValuationField.Examples.Qp
open RamificationTheory.HilbertRamification
open scoped ValuativeRel Pointwise

namespace JannsenWingberg.ArithmeticTame

variable (p : ℕ) [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "Ω" => SeparableClosure K
local notation "A" => ℤ_[p]
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat A Ω)
local notation "G" => Gal(Ω/K)
local notation "W" => localSeparableValuationSubring K

private theorem padicIntegralClosure_eq_localSeparableValuationSubring :
    (integralClosure A Ω).toSubring = (W).toSubring := by
  let F := padicCompleteDVF p
  let V := F.valuation.valuationSubring
  let : HenselianRing V (IsLocalRing.maximalIdeal V) := F.henselianRing
  let : F.valuation.HasExtension (W).valuation :=
    padicLocalFieldValuation_hasExtension_of_localCompleteDVF p (W).valuation
  let : V.valuation.HasExtension (W).valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change (W).valuation (algebraMap K Ω x) ≤ 1 ↔ V.valuation x ≤ 1
    exact (Valuation.HasExtension.val_map_le_one_iff F.valuation (W).valuation x).trans
      (V.valuation_le_one_iff x).symm
  let e : A ≃+* V := padicIntEquivValuationSubring p
  have he : (algebraMap V Ω).comp e.toRingHom = algebraMap A Ω := by
    ext x
    rfl
  have hV : (W).toSubring = (integralClosure V Ω).toSubring := by
    rw [← ValuationSubring.valuationSubring_valuation (W)]
    exact ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing
      V (W).valuation
  rw [hV]
  ext x
  change IsIntegral A x ↔ IsIntegral V x
  exact e.isIntegral_iff he x

private theorem valuationSubring_inertia_of_localResidueDegree_eq_one
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (g : Gal(SeparableClosure L/L))
    (hg : localResidueDegree L g = 1) :
    LocalClassFieldTheory.toDecompositionGroupOfEqTop L (localSeparableValuationSubring L)
      (localSeparableDecompositionGroup_eq_top L) g ∈
        ValuationSubring.inertiaGroup L (localSeparableValuationSubring L) := by
  let k := ValuationSubring.decompositionResidueField L (localSeparableValuationSubring L)
  let R := ValuationSubring.selectedResidueField (localSeparableValuationSubring L)
  let D := residueAbsoluteDegreeIn k R
  let ρ := localSeparableResidueAlgAction L
  have hρ : ρ g = 1 := by
    apply (residueAbsoluteFrobeniusEquivIn k R).symm.injective
    change D (ρ g) = D 1
    exact hg.trans (map_one D).symm
  rw [← ValuationSubring.decompositionGroupResidueAction_ker]
  exact hρ

attribute [local instance] normalizationCommAlgGaloisAction

private theorem normalization_inertia_of_localResidueDegree_eq_one
    (A₀ : Type*) (L : Type*) [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀]
    [Field L] [Algebra A₀ L] [IsFractionRing A₀ L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra A₀ (SeparableClosure L)] [IsScalarTower A₀ L (SeparableClosure L)]
    [IsLocalRing (normalizationCommAlgCat A₀ (SeparableClosure L)).carrier]
    (Q : Ideal (normalizationCommAlgCat A₀ (SeparableClosure L)).carrier) [Q.IsMaximal]
    (hClosure : (integralClosure A₀ (SeparableClosure L)).toSubring =
      (localSeparableValuationSubring L).toSubring)
    (g : Gal(SeparableClosure L/L)) (hg : localResidueDegree L g = 1) :
    g ∈ (actualNormalizationInertiaInclusion A₀ L (SeparableClosure L) Q).hom'.range := by
  let B₀ := (normalizationCommAlgCat A₀ (SeparableClosure L)).carrier
  let W₀ := localSeparableValuationSubring L
  let e : B₀ ≃+* W₀ := RingEquiv.subringCongr hClosure
  let d := LocalClassFieldTheory.toDecompositionGroupOfEqTop L W₀
    (localSeparableDecompositionGroup_eq_top L) g
  have hd : d ∈ ValuationSubring.inertiaGroup L W₀ :=
    valuationSubring_inertia_of_localResidueDegree_eq_one L g hg
  have hx (x : B₀) : g • x - x ∈ Q := by
    rw [IsLocalRing.eq_maximalIdeal (inferInstance : Q.IsMaximal), IsLocalRing.mem_maximalIdeal]
    intro hUnit
    let j := normalizationCommAlgInclusion A₀ (SeparableClosure L)
    have he : (e (g • x - x) : SeparableClosure L) = g (j x) - j x := by
      change j (g • x - x) = _
      rw [map_sub]
      exact congrArg (· - j x)
        (DFunLike.congr_fun
          (normalizationCommAlg_action_comp_inclusion A₀ L (SeparableClosure L) g) x).symm
    have hnonunit :=
      (_root_.HilbertRamification.ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits W₀ d).mp
        hd (e x)
    have hz : (e (g • x - x) : SeparableClosure L) ∈ W₀.nonunits := he.symm ▸ hnonunit
    exact (IsLocalRing.mem_maximalIdeal _).mp (W₀.coe_mem_nonunits_iff.mp hz)
      (hUnit.map e.toMonoidHom)
  exact ⟨⟨g, hx⟩, rfl⟩

/-- Intrinsic local inertia over the p-adic field belongs to the inertia of its
literal normalization, so it has degree zero under the actual tame projection. -/
theorem padicTameDegree_projection_eq_one_of_localResidueDegree_eq_one
    (Q : Ideal B) [Q.IsMaximal] (g : G) (hg : localResidueDegree K g = 1) :
    padicTameDegree p Q (padicTameProjection p Q g) = 1 := by
  let : IsLocalRing B := padicNormalization_isLocalRing p
  obtain ⟨i, hi⟩ := normalization_inertia_of_localResidueDegree_eq_one A K Q
    (padicIntegralClosure_eq_localSeparableValuationSubring p) g hg
  change padicTameProjection p Q g ∈ (padicTameDegree p Q).toMonoidHom.ker
  rw [padicTameDegree_ker]
  exact ⟨(actualTameQuotientProjection A K Ω Q).hom' i,
    (padicTameInertia_projection p Q i).trans (congrArg (padicTameProjection p Q) hi)⟩

/-- Intrinsic local inertia is contained in the kernel of the original native
normalization degree for every nonarchimedean local field. -/
theorem localTameDegree_projection_eq_one_of_localResidueDegree_eq_one
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (Q : Ideal (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier) [Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier :=
      localNormalization_isLocalRing L (SeparableClosure L)
    let _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
    ∀ (g : Gal(SeparableClosure L/L)), localResidueDegree L g = 1 →
      LocalTame.degree 𝒪[L] L (SeparableClosure L) Q
        (LocalTame.projection 𝒪[L] L (SeparableClosure L) Q g) = 1 := by
  intro instLocal instResidue g hg
  let V := (ValuativeRel.valuation L).valuationSubring
  let W₀ := localSeparableValuationSubring L
  let : HenselianRing V (IsLocalRing.maximalIdeal V) := (localCompleteDVF L).henselianRing
  let : (ValuativeRel.valuation L).HasExtension W₀.valuation :=
    localSeparableValuationHasExtension L
  let : V.valuation.HasExtension W₀.valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change W₀.valuation (algebraMap L (SeparableClosure L) x) ≤ 1 ↔ V.valuation x ≤ 1
    exact (Valuation.HasExtension.val_map_le_one_iff (ValuativeRel.valuation L)
      W₀.valuation x).trans (V.valuation_le_one_iff x).symm
  have hClosure : (integralClosure 𝒪[L] (SeparableClosure L)).toSubring = W₀.toSubring := by
    rw [← ValuationSubring.valuationSubring_valuation W₀]
    exact (ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing
      V W₀.valuation).symm
  rw [LocalTame.degree_projection]
  change g ∈ (LocalTame.absoluteDegree 𝒪[L] L (SeparableClosure L) Q).toMonoidHom.ker
  rw [LocalTame.absoluteDegree_ker]
  exact normalization_inertia_of_localResidueDegree_eq_one 𝒪[L] L Q hClosure g hg

end JannsenWingberg.ArithmeticTame
