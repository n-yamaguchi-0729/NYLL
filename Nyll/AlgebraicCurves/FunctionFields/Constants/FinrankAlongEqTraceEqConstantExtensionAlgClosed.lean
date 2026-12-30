/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Mathlib.FieldTheory.LinearDisjoint
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Trace.Basic

import Nyll.SchemeTheory.RingTheory.FieldExtensions.FractionFieldTensorDomain
import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.FinrankAdjoinEqCardMulMemSpan

/-!
# Degree and trace of a map after extending constants

The scalar extension of the source is a fraction field of a tensor product. After tensoring
with the target, localization preserves the domain property from Stacks 00I7. Finiteness then
makes this tensor product a field, so the canonical comparison is injective without a basis
calculation. Its range contains all generators of the target.
-/

public section

namespace AlgebraicCurves.FunctionFields.Proofs
namespace FinrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed

open AlgebraicCurve
open scoped TensorProduct

namespace TRGBody

private theorem tensor_isField {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [IsAlgClosed K] [Algebra K F] [Algebra K E] [Algebra F FE] [Algebra E FE]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (htr : ∃ x : FE, Transcendental E x)
    (full : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (L : Type*) [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Module.Finite F L] : IsField (FE ⊗[F] L) := by
  let R := F ⊗[K] E
  let μ : E ⊗[K] F →ₐ[E] FE := Algebra.TensorProduct.lift (Algebra.ofId E FE)
    (IsScalarTower.toAlgHom K F FE) (fun _ _ => Commute.all _ _)
  have inj : Function.Injective μ := constantExtensionMulMap_injective hfg htr full
  let swap := Algebra.TensorProduct.comm K F E
  let : Algebra R FE := (μ.toRingHom.comp swap.toRingEquiv.toRingHom).toAlgebra
  have : FaithfulSMul R FE :=
    (faithfulSMul_iff_algebraMap_injective R FE).mpr (inj.comp swap.injective)
  have : IsScalarTower F R FE := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap F FE a = μ (swap (a ⊗ₜ[K] (1 : E)))
    rw [Algebra.TensorProduct.comm_tmul]
    change _ = algebraMap E FE 1 * algebraMap F FE a
    rw [map_one, one_mul]
  have : IsDomain R := isDomain_tensorProduct_of_isAlgClosed K F E
  have : IsFractionRing R FE := by
    have images : Algebra.adjoin E (Set.range (algebraMap F FE)) ≤ μ.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      refine ⟨(1 : E) ⊗ₜ[K] a, ?_⟩
      change algebraMap E FE 1 * algebraMap F FE a = _
      rw [map_one, one_mul]
    refine IsFractionRing.of_field R FE fun z => ?_
    have hz : z ∈ IntermediateField.adjoin E (Set.range (algebraMap F FE)) := by
      rw [full]
      exact IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, h⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    obtain ⟨u, hu⟩ := images ha
    obtain ⟨v, hv⟩ := images hb
    refine ⟨swap.symm u, swap.symm v, ?_⟩
    change z = μ (swap (swap.symm u)) / μ (swap (swap.symm v))
    erw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hu, hv]
    exact h
  have : IsDomain (L ⊗[K] E) := isDomain_tensorProduct_of_isAlgClosed K L E
  have : IsDomain (R ⊗[F] L) := by
    let e := (Algebra.TensorProduct.comm F R L).trans
      (Algebra.TensorProduct.cancelBaseChange K F F L E)
    exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.injective
  have : IsDomain (FE ⊗[F] L) :=
    Algebra.TensorProduct.isDomain_of_isFractionRing_left_of_flat (B := R)
      (algebraMap F L).injective
  exact Algebra.TensorProduct.isField_of_isAlgebraic F FE L (.inr inferInstance)

theorem span_range_algebraMap_eq_top
    (K F F' : Type*) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ)
    (E FE F'E : Type*) [Field E] [Field FE] [Field F'E] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F'
      F'E]
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φE : FE →ₐ[E] F'E) (hφcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f)) :
    letI := algebraAlong φE
    Submodule.span FE (Set.range (algebraMap F' F'E)) = ⊤ := by
  let : Algebra F F' := algebraAlong φ
  let : Algebra FE F'E := algebraAlong φE
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : IsScalarTower E FE F'E := isScalarTower_along φE
  let : Algebra F F'E := ((algebraMap F' F'E).comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' F'E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F FE F'E := IsScalarTower.of_algebraMap_eq fun z => (hφcomm z).symm
  have : Module.Finite F F' := hfin
  let m : FE ⊗[F] F' →ₐ[FE] F'E := Algebra.TensorProduct.lift (Algebra.ofId FE F'E)
    (IsScalarTower.toAlgHom F F' F'E) (fun _ _ => Commute.all _ _)
  have unit (y : F') : m ((1 : FE) ⊗ₜ[F] y) = algebraMap F' F'E y := by
    change algebraMap FE F'E 1 * algebraMap F' F'E y = _
    rw [map_one, one_mul]
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨a, rfl⟩ := tensor_surjective_of_adjoin_range_eq_top m unit hgen' z
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul c u =>
    change algebraMap FE F'E c * algebraMap F' F'E u ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨u, rfl⟩)

theorem linearIndependent_algebraMap
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (_hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type*) [Field F'] [Algebra K F']
    (hfg' : ∃ x' : F', Transcendental K x' ∧
      FiniteDimensional (IntermediateField.adjoin K ({x'} : Set F')) F')
    (φ : F →ₐ[K] F')
    (E FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    (_hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (F'E : Type*) [Field F'E] [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E]
    [IsScalarTower K E F'E] [IsScalarTower K F' F'E]
    (_hfgE' : ∃ x' : F'E, Transcendental E x' ∧
      FiniteDimensional (IntermediateField.adjoin E ({x'} : Set F'E)) F'E)
    (_hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φE : FE →ₐ[E] F'E) (hφcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    {ι : Type*} (b : ι → F') (hb : letI := algebraAlong φ; LinearIndependent F b) :
    letI := algebraAlong φE
    LinearIndependent FE (fun i => algebraMap F' F'E (b i)) := by
  let : Algebra F F' := algebraAlong φ
  let : Algebra FE F'E := algebraAlong φE
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : IsScalarTower E FE F'E := isScalarTower_along φE
  let : Algebra F F'E := ((algebraMap F' F'E).comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' F'E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F FE F'E := IsScalarTower.of_algebraMap_eq fun z => (hφcomm z).symm
  have : Module.Finite F F' := by
    obtain ⟨x, hx, -⟩ := _hfg
    exact finiteAlong_of_functionField φ hx hfg'
  let : Field (FE ⊗[F] F') :=
    (tensor_isField _hfg (_hfgE.imp fun _ h => h.1) hgen F').toField
  let m : FE ⊗[F] F' →ₐ[FE] F'E := Algebra.TensorProduct.lift (Algebra.ofId FE F'E)
    (IsScalarTower.toAlgHom F F' F'E) (fun _ _ => Commute.all _ _)
  have unit (y : F') : m ((1 : FE) ⊗ₜ[F] y) = algebraMap F' F'E y := by
    change algebraMap FE F'E 1 * algebraMap F' F'E y = _
    rw [map_one, one_mul]
  have hli := (Module.Flat.linearIndependent_one_tmul (S := FE)
    (show LinearIndependent F b from hb))
    |>.map' m.toLinearMap (LinearMap.ker_eq_bot.mpr m.injective)
  have eq : m.toLinearMap ∘ (fun i => (1 : FE) ⊗ₜ[F] b i) =
      fun i => algebraMap F' F'E (b i) := funext fun i => unit (b i)
  rw [eq] at hli
  exact hli

end TRGBody

/-- The tensor comparison works without algebraic closedness of the enlarged
constant field. The pure tensor formula fixes the comparison on the old field. -/
theorem _root_.AlgebraicCurve.exists_constantExtension_tensor_equiv
    {K F E FE L LE : Type*} [Field K] [Field F] [Field E] [Field FE] [Field L] [Field LE]
    [IsAlgClosed K] [Algebra K F] [Algebra K E] [Algebra F FE] [Algebra E FE]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Module.Finite F L]
    [Algebra F LE] [Algebra L LE] [Algebra FE LE] [Algebra E LE]
    [IsScalarTower F L LE] [IsScalarTower F FE LE] [IsScalarTower E FE LE]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (htr : ∃ x : FE, Transcendental E x)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (full : IntermediateField.adjoin E (Set.range (algebraMap L LE)) = ⊤) :
    ∃ e : FE ⊗[F] L ≃ₐ[FE] LE, ∀ y : L, e ((1 : FE) ⊗ₜ[F] y) = algebraMap L LE y := by
  let : Field (FE ⊗[F] L) :=
    (TRGBody.tensor_isField hfg htr hgen L).toField
  let m : FE ⊗[F] L →ₐ[FE] LE := Algebra.TensorProduct.lift (Algebra.ofId FE LE)
    (IsScalarTower.toAlgHom F L LE) (fun _ _ => Commute.all _ _)
  have unit (y : L) : m ((1 : FE) ⊗ₜ[F] y) = algebraMap L LE y := by
    change algebraMap FE LE 1 * algebraMap L LE y = _
    rw [map_one, one_mul]
  let e := AlgEquiv.ofBijective m ⟨m.injective,
    tensor_surjective_of_adjoin_range_eq_top m unit full⟩
  exact ⟨e, unit⟩

theorem _root_.AlgebraicCurve.finrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type*) [Field F'] [Algebra K F'] [IsCurveOver K F']
    (hfg' : ∃ x' : F', Transcendental K x' ∧
      FiniteDimensional (IntermediateField.adjoin K ({x'} : Set F')) F')
    (φ : F →ₐ[K] F') (_hφ : φ.toRingHom.IsIntegral)
    (E FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE] [IsAlgClosed E] [IsCurveOver E FE]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (F'E : Type*) [Field F'E] [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E]
    [IsScalarTower K E F'E] [IsScalarTower K F' F'E] [IsCurveOver E F'E]
    (hfgE' : ∃ x' : F'E, Transcendental E x' ∧
      FiniteDimensional (IntermediateField.adjoin E ({x'} : Set F'E)) F'E)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φE : FE →ₐ[E] F'E)
    (hφcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (_hφE : φE.toRingHom.IsIntegral) :
    FiniteAlong K φ ∧ FiniteAlong E φE ∧ finrankAlong E φE = finrankAlong K φ ∧
    ∀ u : F',
      (letI := algebraAlong φE; Algebra.trace FE F'E (algebraMap F' F'E u)) =
        algebraMap F FE (letI := algebraAlong φ; Algebra.trace F F' u) := by
  let : Algebra F F' := algebraAlong φ
  let : Algebra FE F'E := algebraAlong φE
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : IsScalarTower E FE F'E := isScalarTower_along φE
  let : Algebra F F'E := ((algebraMap F' F'E).comp (algebraMap F F')).toAlgebra
  have : IsScalarTower F F' F'E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F FE F'E := IsScalarTower.of_algebraMap_eq fun z => (hφcomm z).symm
  have fin : FiniteAlong K φ := by
    obtain ⟨x, hx, -⟩ := hfg
    exact finiteAlong_of_functionField φ hx hfg'
  have finE : FiniteAlong E φE := by
    obtain ⟨x, hx, -⟩ := hfgE
    exact finiteAlong_of_functionField φE hx hfgE'
  have : Module.Finite F F' := fin
  obtain ⟨e, unit⟩ := exists_constantExtension_tensor_equiv hfg
    (hfgE.imp fun _ h => h.1) hgen hgen'
  refine ⟨fin, finE, ?_, ?_⟩
  · change Module.finrank FE F'E = Module.finrank F F'
    exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_baseChange (R := FE) (S := F)
      (M' := F'))
  · intro u
    change Algebra.trace FE F'E (algebraMap F' F'E u) = algebraMap F FE (Algebra.trace F F' u)
    have he : e ((1 : FE) ⊗ₜ[F] u) = algebraMap F' F'E u := unit u
    rw [← he, Algebra.trace_eq_of_algEquiv, Algebra.trace_apply, ← Algebra.baseChange_lmul,
      LinearMap.trace_baseChange, Algebra.trace_apply]

end FinrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed
end AlgebraicCurves.FunctionFields.Proofs
