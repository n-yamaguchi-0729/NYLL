/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Cartier.KwCartCEqCartierLaws
public import Nyll.AlgebraicCurves.Differentials.Cartier.KwCartCPowSmulDEqZero
public import Nyll.AlgebraicCurves.Differentials.Cartier.KwCartCPowPredSmulD
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-! # Cartier's operator from a separating coordinate -/

@[expose] public section

namespace AlgebraicCurve

open KaehlerDifferential Cartier PthPower IntermediateField

universe u v

theorem cartierOperator_existsUnique {K : Type u} {F : Type v} [Field K]
  [Field F]
    [Algebra K F] [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ∃! C : Ω[F⁄K] →+ Ω[F⁄K],
      (∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω) ∧
      (∀ f : F, C (KaehlerDifferential.D K F f) = 0) ∧
      (∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f) := by
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_finiteDimensional_adjoin_simple (inferInstance : FiniteDimensional K⟮x⟯ F)
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨t, tr, _, sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have dt := D_ne_zero_of_transcendental K t tr
  have span := span_D_eq_top_of_transcendental K t tr
  have separable := isSeparable_adjoinPthPowers_of_isSeparable_adjoin (ℓ := p) t sep
  have degree := minpoly_pthPowers_natDegree_eq (ℓ := p) dt
  let A := AddMonoidHom.mk' (cartier t dt span separable degree)
    (cartier_add t dt span separable degree)
  refine ⟨A, ⟨cartier_pow_smul t dt span separable degree, ?_,
    cartier_pow_pred_smul_D t dt span separable degree⟩, ?_⟩
  · intro f
    simpa only [pow_zero, one_smul] using!
      cartier_pow_smul_D_eq_zero t dt span separable degree f (i := 0) (Fact.out : p.Prime).one_lt
  · rintro C ⟨semi, kernel, log⟩
    exact AddMonoidHom.ext fun ω =>
      (cartier_eq_of_cartierLaws p x t dt span separable degree C semi kernel log ω).symm

end AlgebraicCurve
