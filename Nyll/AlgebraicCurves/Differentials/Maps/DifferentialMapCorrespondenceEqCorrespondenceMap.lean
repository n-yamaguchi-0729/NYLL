/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.FinrankAlongEqTraceEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace

/-! # Correspondences and extension of the constant field -/

public section

namespace AlgebraicCurve.Differential

/-- A commutative square with two different base fields induces a commutative
square of differential maps. Checking on the universal derivation suffices. -/
theorem map_pullbackAlong_of_square {K F L E M N : Type*}
    [Field K] [Field F] [Field L] [Field E] [Field M] [Field N]
    [Algebra K F] [Algebra K L] [Algebra K E] [Algebra F M] [Algebra L N]
    [Algebra K M] [Algebra K N] [Algebra E M] [Algebra E N]
    [IsScalarTower K E M] [IsScalarTower K F M]
    [IsScalarTower K E N] [IsScalarTower K L N]
    (f : F →ₐ[K] L) (g : M →ₐ[E] N)
    (sq : ∀ x, g (algebraMap F M x) = algebraMap L N (f x)) (ω : Ω[F⁄K]) :
    KaehlerDifferential.map K E L N (pullbackAlong f ω) =
      pullbackAlong g (KaehlerDifferential.map K E F M ω) := by
  let : Algebra F L := algebraAlong f
  let : Algebra M N := algebraAlong g
  have : IsScalarTower K F L := isScalarTower_along f
  have : IsScalarTower E M N := isScalarTower_along g
  let : Algebra F N := ((algebraMap L N).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq (fun x => (sq x).symm)
  let left := ((KaehlerDifferential.map K E L N).restrictScalars F).comp
    (KaehlerDifferential.map K K F L)
  let right := ((KaehlerDifferential.map E E M N).restrictScalars F).comp
    (KaehlerDifferential.map K E F M)
  have natural : left = right := by
    refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K F) fun x => ?_
    change KaehlerDifferential.map K E L N (pullbackAlong f (KaehlerDifferential.D K F x)) =
      pullbackAlong g (KaehlerDifferential.map K E F M (KaehlerDifferential.D K F x))
    rw [pullbackAlong_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D, pullbackAlong_D, sq]
  exact LinearMap.congr_fun natural ω

theorem map_correspondence_eq_correspondence_map_of_separableAlong_of_constantFieldExtension
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type*) [Field F'] [Algebra K F'] [IsCurveOver K F']
    (hfg' : ∃ x' : F', Transcendental K x' ∧
      FiniteDimensional (IntermediateField.adjoin K ({x'} : Set F')) F')
    (φ ψ : F →ₐ[K] F') (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ)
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
    (hfinE : FiniteAlong E φE) (hsepE : SeparableAlong E φE) :
    (∀ ω : Ω[F⁄K], KaehlerDifferential.map K E F' F'E (Differential.pullbackAlong ψ ω) =
        Differential.pullbackAlong ψE (KaehlerDifferential.map K E F FE ω)) ∧
    (∀ η : Ω[F'⁄K], KaehlerDifferential.map K E F FE (Differential.traceAlong φ η) =
        Differential.traceAlong φE (KaehlerDifferential.map K E F' F'E η)) ∧
    (∀ ω : Ω[F⁄K], KaehlerDifferential.map K E F FE (Differential.correspondence φ ψ ω) =
        Differential.correspondence φE ψE (KaehlerDifferential.map K E F FE ω)) := by
  obtain ⟨-, -, -, baseTrace⟩ :=
    finrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed K F hfg F' hfg' φ
      (show φ.toRingHom.Finite from hfin).to_isIntegral E FE hfgE hgen F'E hfgE' hgen'
      φE hφcomm (show φE.toRingHom.Finite from hfinE).to_isIntegral
  have pull := map_pullbackAlong_of_square ψ ψE hψcomm
  have trace (η : Ω[F'⁄K]) : KaehlerDifferential.map K E F FE (traceAlong φ η) =
      traceAlong φE (KaehlerDifferential.map K E F' F'E η) := by
    let : Algebra F F' := algebraAlong φ
    have : IsScalarTower K F F' := isScalarTower_along φ
    have : Algebra.IsSeparable F F' := hsep
    induction η using induction_smul_map K F F' with
    | add u v hu hv => simp only [map_add, hu, hv]
    | pure a ω =>
      change KaehlerDifferential.map K E F FE (traceAlong φ (a • pullbackAlong φ ω)) =
        traceAlong φE (KaehlerDifferential.map K E F' F'E (a • pullbackAlong φ ω))
      rw [traceAlong_smul_pullbackAlong φ hsep, map_smul, map_smul,
        map_pullbackAlong_of_square φ φE hφcomm, ← algebraMap_smul F'E a,
        traceAlong_smul_pullbackAlong φE hsepE, baseTrace a, algebraMap_smul]
  refine ⟨pull, trace, fun ω => ?_⟩
  rw [correspondence_apply, correspondence_apply, trace, pull]

end AlgebraicCurve.Differential
