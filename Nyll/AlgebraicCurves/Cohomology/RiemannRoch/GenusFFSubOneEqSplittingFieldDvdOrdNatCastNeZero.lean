/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.FieldTheory.KummerExtension
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedCurve
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.DegreeCanonicalDivisorEq
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Geometry.MapNeZeroTame
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.TwoMulGenusSubTwoEqDegreeCanonical
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqOneDvdOrdSeparable
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubOneGeSplittingFieldXPowSubC
public import Nyll.AlgebraicCurves.FunctionFields.Kummer.KummerCoverFinrankEq

/-! # Unramified Kummer genus via the empty support -/

public section

namespace AlgebraicCurve

open Polynomial

theorem genusFF_sub_one_eq_of_isSplittingField_of_forall_dvd_ord_of_natCast_ne_zero
    {L : Type*} [Field L] [IsAlgClosed L]
    {F : Type*} [Field F] [Algebra L F]
    (hF : ∃ x : F, Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L ({x} : Set F)) F)
    {q : ℕ} [Fact q.Prime] (hq : (q : L) ≠ 0) {f : F} (hf : ∀ g : F, g ^ q ≠ f)
    (hdvd : ∀ P : Place L F, (q : ℤ) ∣ P.ord f)
    (F' : Type*) [Field F'] [Algebra F F'] [Algebra L F'] [IsScalarTower L F F']
    [IsSplittingField F F' (X ^ q - C f)] :
    (genusFF L F' : ℤ) - 1 = q * ((genusFF L F : ℤ) - 1) := by
  have prime : q.Prime := Fact.out
  have : NeZero (q : L) := ⟨hq⟩
  have : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨ζ, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L q
  have roots : (primitiveRoots q F).Nonempty :=
    ⟨_, (mem_primitiveRoots prime.pos).mpr
      (primitive.map_of_injective (algebraMap L F).injective)⟩
  have rank := KummerCover.finrank_eq (L := F') roots hf
  have nz : f ≠ 0 := fun h => hf 0 ((zero_pow prime.ne_zero).trans h.symm)
  have eq := kummer_genus_on_support hF q hq f nz F' rank ∅ (fun v _ => hdvd v)
  rw [Finset.sum_empty, add_zero, mul_left_comm] at eq
  exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) eq.symm

end AlgebraicCurve
