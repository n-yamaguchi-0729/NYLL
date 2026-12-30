/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantFieldDescentFinset
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-! # Descent of a curve with canonical divisor to countable constants -/

public section

namespace AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldDescent

open AlgebraicCurve

universe u v

namespace W4B

theorem hasCanonicalDivisor_of_charZero' (K F : Type*) [Field K] [Field F] [Algebra K F]
    [CharZero K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    HasCanonicalDivisor (K := K) (F := F) := by
  have : Algebra.EssFiniteType K F := by
    obtain ⟨_, tr, fd⟩ := hfg
    exact essFiniteType_of_transcendental_of_finiteDimensional tr fd
  have : PerfectField K := PerfectField.ofCharZero
  exact hasCanonicalDivisor_of_isCurveOver

end W4B

theorem _root_.AlgebraicCurve.exists_constantFieldDescent (K : Type u) (F : Type v) [Field K]
  [Field F]
    [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] :
    ∃ (K₀ : Type u) (F₀ : Type v) (_ : Field K₀) (_ : Field F₀)
      (_ : Algebra K₀ F₀) (_ : Algebra K₀ K) (_ : Algebra F₀ F) (_ : Algebra K₀ F)
      (_ : IsScalarTower K₀ K F) (_ : IsScalarTower K₀ F₀ F) (_ : Algebra K₀ ℂ)
      (_ : IsAlgClosed K₀) (_ : Countable K₀)
      (_ : IsCurveOver K₀ F₀) (_ : HasCanonicalDivisor (K := K₀) (F := F₀)),
      (∃ x : F₀, Transcendental K₀ x ∧
        FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀) ∧
      IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤ := by
  obtain ⟨k, E, _, _, _, _, _, _, _, _, embedding, _, _, curve, model, full, _⟩ :=
    exists_constantFieldDescent_finset K F hfg ∅
  have : CharZero k := RingHom.charZero (algebraMap k K)
  exact ⟨k, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, embedding, inferInstance, inferInstance, curve,
    W4B.hasCanonicalDivisor_of_charZero' k E model, model, full⟩

end AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldDescent
