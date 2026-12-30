/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueGalois
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuativeExtension

/-! # A uniformizer fixed by a subgroup acting faithfully on the residue field -/

public section

namespace LocalFieldTheory

open scoped ValuativeRel
open _root_.LocalFieldTheory.IsNonarchimedeanLocalField

/-- A subgroup of a finite local Galois group that acts faithfully on the residue field fixes
a uniformizer. The upper field has ramification index one over the subgroup's fixed field. -/
theorem exists_fixed_uniformizer_of_residue_injective
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (H : Subgroup Gal(L/K))
    (hH : Function.Injective
      ((galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).comp H.subtype)) :
    ∃ ϖ : 𝒪[L], Irreducible ϖ ∧
      ∀ σ : H, galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ.val ϖ = ϖ := by
  let E := IntermediateField.fixedField H
  let : TopologicalSpace E :=
    (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  have : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  have : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  have : IsIntegralClosure 𝒪[E] 𝒪[K] E := localCompleteDVF_integerRing_isIntegralClosure K E
  have : (ValuativeRel.valuation E).HasExtension (ValuativeRel.valuation L) :=
    valuation_hasExtension_of_integralClosure_tower K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : IsIntegralClosure 𝒪[L] 𝒪[E] L := localCompleteDVF_integerRing_isIntegralClosure E L
  have : Module.Finite 𝒪[E] 𝒪[L] := localCompleteDVF_integerRing_moduleFinite E L
  let e : H ≃* Gal(L/E) := IntermediateField.subgroupEquivAlgEquiv H
  let r := galoisGroupResidueAlgEquivHomOfIsIntegralClosure E L
  have hresidue (σ : Gal(L/E)) (x : 𝓀[L]) :
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L (e.symm σ).val x = r σ x := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    change galoisGroupResidueFieldEquivOfIsIntegralClosure K L (e.symm σ).val
        (IsLocalRing.residue 𝒪[L] a) =
      galoisGroupResidueFieldEquivOfIsIntegralClosure E L σ (IsLocalRing.residue 𝒪[L] a)
    rw [galoisGroupResidueFieldEquivOfIsIntegralClosure_residue,
      galoisGroupResidueFieldEquivOfIsIntegralClosure_residue]
    apply congrArg (IsLocalRing.residue 𝒪[L])
    apply Subtype.ext
    simp only [galoisGroupIntegerRingEquivOfIsIntegralClosure_apply]
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H σ) (a : L)
  have hr : Function.Injective r := by
    intro σ τ h
    apply e.symm.injective
    apply hH
    apply AlgEquiv.ext
    intro x
    exact (hresidue σ x).trans ((congrArg (fun g : 𝓀[L] ≃ₐ[𝓀[E]] 𝓀[L] => g x) h).trans
      (hresidue τ x).symm)
  have hUnramified : IsUnramifiedValuedExtension E L := by
    refine ⟨?_⟩
    rw [← galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_ramificationIdx E L]
    change Nat.card r.ker = 1
    rw [(MonoidHom.ker_eq_bot_iff r).2 hr, Subgroup.card_bot]
  refine ⟨integerRingMapOfValuationExtension E L (chosenIntegerRingUniformizer E),
    integerRingMap_uniformizer_irreducible_of_unramifiedValuation E L, ?_⟩
  intro σ
  apply Subtype.ext
  rw [galoisGroupIntegerRingEquivOfIsIntegralClosure_apply]
  change σ.val (algebraMap E L (chosenIntegerRingUniformizer E : E)) =
    algebraMap E L (chosenIntegerRingUniformizer E : E)
  exact (e σ).commutes (chosenIntegerRingUniformizer E : E)

end LocalFieldTheory
