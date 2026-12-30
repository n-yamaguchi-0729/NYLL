/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Pullback under extension of constants

Restriction and change of constants commute on valuation rings, including
the improper ring. A proper restriction determines a unique place.
-/

public section

open AlgebraicCurve

theorem AlgebraicCurve.Place.comap_restrictAlong_square
    {K F F' E FE F'E : Type*} [Field K] [Field F] [Field F'] [Field E] [Field FE] [Field F'E]
    [Algebra K F] [Algebra K F'] [Algebra E FE] [Algebra E F'E]
    [Algebra F FE] [Algebra F' F'E]
    (φ : F →ₐ[K] F') (φE : FE →ₐ[E] F'E) (hφE : φE.toRingHom.IsIntegral)
    (hcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (w : Place E F'E) :
    (w.restrictAlong φE hφE).toValuationSubring.comap (algebraMap F FE) =
      (w.toValuationSubring.comap (algebraMap F' F'E)).comap φ.toRingHom := by
  refine SetLike.ext fun f => ?_
  change φE (algebraMap F FE f) ∈ w.toValuationSubring ↔
    algebraMap F' F'E (φ f) ∈ w.toValuationSubring
  rw [hcomm]

namespace AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_liesOver_of_liesOver

open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace A1Aux
open _root_.AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem restrictAlong_toValuationSubring (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') :
    (w.restrictAlong φ hφ).toValuationSubring = w.toValuationSubring.comap φ.toRingHom :=
  rfl

theorem mem_restrictAlong_iff (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (f : F) :
    f ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ φ f ∈ w.toValuationSubring :=
  Iff.rfl

end AlgebraicCurve.A1Aux

theorem _root_.AlgebraicCurve.Divisor.pullbackAlong_liesOver_of_liesOver
    (K F F' E FE F'E : Type*) [Field K] [Field F] [Field F'] [Field E] [Field FE] [Field F'E]
    [Algebra K F] [Algebra K F'] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
      [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F'
      F'E]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K x ∧ FiniteDimensional ↥(IntermediateField.adjoin K ({x} :
      Set F')) F')
    (hfgE : ∃ x : FE, Transcendental E x ∧ FiniteDimensional ↥(IntermediateField.adjoin E ({x} :
      Set FE)) FE)
    (hfgE' : ∃ x : F'E, Transcendental E x ∧ FiniteDimensional ↥(IntermediateField.adjoin E ({x} :
      Set F'E)) F'E)
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K F'] [AlgebraicCurve.IsCurveOver
      E FE] [AlgebraicCurve.IsCurveOver E F'E]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (φE : FE →ₐ[E] F'E) (hφE :
      φE.toRingHom.IsIntegral)
    (hcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (D : AlgebraicCurve.Divisor K F) (DE : AlgebraicCurve.Divisor E FE)
    (hover : ∀ (v' : AlgebraicCurve.Place E FE) (v : AlgebraicCurve.Place K F),
      v'.toValuationSubring.comap (algebraMap F FE) = v.toValuationSubring → DE v' = D v)
    (hoff : ∀ v' : AlgebraicCurve.Place E FE,
      (∀ v : AlgebraicCurve.Place K F, v'.toValuationSubring.comap (algebraMap F FE) ≠
        v.toValuationSubring) → DE v' = 0) :
    (∀ (w' : AlgebraicCurve.Place E F'E) (w : AlgebraicCurve.Place K F'),
        w'.toValuationSubring.comap (algebraMap F' F'E) = w.toValuationSubring →
        AlgebraicCurve.Divisor.pullbackAlong φE hφE DE w' = AlgebraicCurve.Divisor.pullbackAlong φ
          hφ D w) ∧
    (∀ w' : AlgebraicCurve.Place E F'E,
        (∀ w : AlgebraicCurve.Place K F', w'.toValuationSubring.comap (algebraMap F' F'E) ≠
          w.toValuationSubring) →
        AlgebraicCurve.Divisor.pullbackAlong φE hφE DE w' = 0) := by
  constructor
  · intro W w over
    have overBase : (W.restrictAlong φE hφE).toValuationSubring.comap (algebraMap F FE) =
        (w.restrictAlong φ hφ).toValuationSubring := by
      exact (Place.comap_restrictAlong_square φ φE hφE hcomm W).trans
        (congrArg (fun S : ValuationSubring F' => S.comap φ.toRingHom) over)
    rw [Divisor.pullbackAlong_apply, Divisor.pullbackAlong_apply, hover _ _ overBase]
    apply congrArg (fun n : ℤ => n * D (w.restrictAlong φ hφ))
    obtain ⟨t, ht⟩ := (w.restrictAlong φ hφ).exists_ord_eq_one
    obtain ⟨_, _, lower, uniqueLower⟩ :=
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
        K F E FE hfg hfgE hgen (w.restrictAlong φ hφ)
    obtain ⟨_, _, upper, uniqueUpper⟩ :=
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
        K F' E F'E hfg' hfgE' hgen' w
    rw [← uniqueLower _ overBase] at lower
    rw [← uniqueUpper _ over] at upper
    have same := congrArg W.ord (hcomm t)
    rw [upper, Place.ord_restrictAlong φE hφE, Place.ord_restrictAlong φ hφ, lower, ht,
      mul_one, mul_one] at same
    exact same
  · intro W outside
    let R := W.toValuationSubring.comap (algebraMap F' F'E)
    have constants : ∀ c : K, algebraMap K F' c ∈ R := by
      intro c
      change algebraMap F' F'E (algebraMap K F' c) ∈ W.toValuationSubring
      rw [← IsScalarTower.algebraMap_apply K F' F'E, IsScalarTower.algebraMap_apply K E F'E]
      exact W.algebraMap_mem' _
    obtain ⟨x, _, fin⟩ := hfg'
    have trivial : R = ⊤ := by
      by_contra proper
      obtain ⟨v, hv, _⟩ := (Place.uniquePlace_iff_proper x R constants).mpr proper
      exact outside v hv.symm
    apply Divisor.pullbackAlong_apply_eq_zero
    apply hoff
    intro v eq
    rw [Place.comap_restrictAlong_square φ φE hφE hcomm] at eq
    apply v.ne_top'
    rw [← eq, show W.toValuationSubring.comap (algebraMap F' F'E) = ⊤ from trivial]
    exact top_unique fun f _ => ValuationSubring.mem_top (φ f)

end AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_liesOver_of_liesOver
