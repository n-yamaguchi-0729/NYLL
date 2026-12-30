/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Derivation.MapPowChar
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.UniquePDigitsTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions

/-!
# Unique p-digit expansion from a nonzero differential
-/

@[expose] public section

open KaehlerDifferential IntermediateField

universe u v

theorem _root_.AlgebraicCurve.pDigits_existsUnique {K : Type u} {F : Type v} [Field K] [Field F]
    [Algebra K F] [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {t : F} (hdt : D K F t ≠ 0) (g : F) :
    ∃! a : Fin p → F, g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hNotPower (a : F) (ha : a ^ p = t) : False := by
    exact hdt (ha ▸ Derivation.map_pow_char_eq_zero (D K F) p a)
  have htr : Transcendental K t := by
    intro hAlg
    let E := K⟮t⟯
    have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_adjoin_simple hAlg.isIntegral
    have : PerfectField E := Algebra.IsAlgebraic.perfectField K
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    let gen : E := ⟨t, mem_adjoin_simple_self K t⟩
    obtain ⟨b, hb⟩ := surjective_frobenius E p gen
    have hMapped := congrArg (algebraMap E F) hb
    change algebraMap E F (frobenius E p b) = t at hMapped
    exact hNotPower (algebraMap E F b) (by simpa only [frobenius_def, map_pow] using hMapped)
  have : FiniteDimensional K⟮t⟯ F :=
    AlgebraicCurve.finiteDimensional_adjoin_of_transcendental x htr
  exact AlgebraicCurve.existsUnique_pDigits_of_transcendental p t htr hNotPower g
