/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Maps.DifferentialMapCorrespondenceEqCorrespondenceMap
public import Nyll.AlgebraicCurves.Differentials.Regular.MapMemPolarDifferentialsMemSpanImage
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerDifferentialMapInjective
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.SeparableAlongCharZero

/-! # Regular differentials and correspondence operators after changing constants -/

public section

namespace AlgebraicCurve.Differential

theorem map_correspondence_regularDifferentials_of_constantFieldExtension
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type*) [Field F'] [Algebra K F'] [IsCurveOver K F']
    (hfg' : ∃ x' : F', Transcendental K x' ∧
      FiniteDimensional (IntermediateField.adjoin K ({x'} : Set F')) F')
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (E FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE] [SMulCommClass E F FE] [IsAlgClosed E]
    [IsCurveOver E FE]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (F'E : Type*) [Field F'E] [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E]
    [IsScalarTower K E F'E] [IsScalarTower K F' F'E] [IsCurveOver E F'E]
    (hfgE' : ∃ x' : F'E, Transcendental E x' ∧
      FiniteDimensional (IntermediateField.adjoin E ({x'} : Set F'E)) F'E)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φE ψE : FE →ₐ[E] F'E)
    (hφcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (hψcomm : ∀ f : F, ψE (algebraMap F FE f) = algebraMap F' F'E (ψ f))
    (hφE : φE.toRingHom.IsIntegral) :
    (∀ ω : Ω[F⁄K], KaehlerDifferential.map K E F FE (Differential.correspondence φ ψ ω) =
        Differential.correspondence φE ψE (KaehlerDifferential.map K E F FE ω)) ∧
    Function.Injective (KaehlerDifferential.map K E F FE) ∧
    (∀ ω ∈ regularDifferentials K F,
        KaehlerDifferential.map K E F FE ω ∈ regularDifferentials E FE) ∧
    (∀ η ∈ regularDifferentials E FE,
        η ∈ Submodule.span E
          (KaehlerDifferential.map K E F FE '' (regularDifferentials K F : Set (Ω[F⁄K])))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap K FE).injective
  obtain ⟨fin, finE, -, -⟩ :=
    finrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed
      K F hfg F' hfg' φ hφ E FE hfgE hgen F'E hfgE' hgen' φE hφcomm hφE
  have commutes :=
    map_correspondence_eq_correspondence_map_of_separableAlong_of_constantFieldExtension
    K F hfg F' hfg' φ ψ fin (separableAlong_of_charZero φ hφ) E FE hfgE hgen F'E hfgE' hgen'
    φE ψE hφcomm hψcomm finE (separableAlong_of_charZero φE hφE)
  refine ⟨commutes.2.2, kaehlerDifferential_map_injective_of_constantFieldExtension hgen, ?_⟩
  have : Algebra.EssFiniteType K F := hfg.elim fun _ h =>
    essFiniteType_of_finiteDimensional_adjoin_simple h.2
  have : Algebra.EssFiniteType E FE := hfgE.elim fun _ h =>
    essFiniteType_of_finiteDimensional_adjoin_simple h.2
  have polar := polarDifferentials_eq_span_of_constantFieldExtension K F E FE hfg hfgE hgen
    dCoordGenerates_of_isCurveOver dCoordGenerates_of_isCurveOver ∅
  have empty : {w : Place E FE | ∃ v ∈ (∅ : Set (Place K F)),
      w.toValuationSubring.comap (algebraMap F FE) = v.toValuationSubring} = ∅ := by
    ext w
    exact ⟨fun ⟨v, hv, _⟩ => (Set.notMem_empty v hv).elim,
      fun hw => (Set.notMem_empty w hw).elim⟩
  rw [empty, polarDifferentials_empty, polarDifferentials_empty] at polar
  rw [polar]
  exact ⟨fun ω hω => Submodule.subset_span ⟨ω, hω, rfl⟩, fun _ h => h⟩

end AlgebraicCurve.Differential
