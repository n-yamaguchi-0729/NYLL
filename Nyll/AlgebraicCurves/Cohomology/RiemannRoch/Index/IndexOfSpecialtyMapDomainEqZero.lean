/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental

/-! # An explicit nonspecial divisor supported above one point -/

public section

namespace AlgebraicCurve

theorem exists_indexOfSpecialty_mapDomain_eq_zero_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (_hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (lift : Place K F → Place K' F')
    (_hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (_hlift_inj : Function.Injective lift) :
    ∃ D : Divisor K F, indexOfSpecialty (K := K') (Finsupp.mapDomain lift D) = 0 := by
  obtain ⟨x, hx, fx⟩ := hfg
  obtain ⟨y, hy, fy⟩ := hfg'
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx fx
  have : Algebra.EssFiniteType K' F' := essFiniteType_of_transcendental_of_finiteDimensional hy fy
  obtain ⟨P⟩ := (stichtenothGenusExists_of_isCurveOver
    (constantsAreBase_of_isAlgClosed_of_transcendental x hx)).1
  have dual : WeilDualityAdelic K' F' :=
    weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists
      riemannRoch_of_essFiniteType (stichtenothGenusExists_of_isCurveOver
        (constantsAreBase_of_isAlgClosed_of_transcendental y hy))
  have : HasCanonicalDivisor (K := K') (F := F') := hasCanonicalDivisor_of_isCurveOver
  have : ∀ v : Place K' F', v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨ω, hw⟩ := exists_ne (0 : KaehlerDifferential K' F')
  refine ⟨Finsupp.single P ((canonicalDivisorOf hw).degree + 1), ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [Finsupp.mapDomain_single, dual hw, ell_eq_zero_of_degree_neg]
  rw [map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one]
  omega

end AlgebraicCurve
