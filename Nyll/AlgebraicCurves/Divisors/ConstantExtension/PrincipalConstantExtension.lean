/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.PrincipalPrincipalPullbackConstants
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpaceMapDomainSubsetSpanImageLSpace
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed

/-! # Descent along the embedding of rational places -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem isPrincipal_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (D : Divisor K F) (D' : Divisor K' F')
    (hD'over : ∀ (v' : Place K' F') (v : Place K F),
      v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring → D' v' = D v)
    (hD'off : ∀ v' : Place K' F',
      (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
        D' v' = 0)
    (hD' : D'.IsPrincipal) :
    D.IsPrincipal := by
  classical
  choose r liesOver order unique using
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F K' F' hfg hfg' hgen
  have inj : Function.Injective r := by
    intro p q eq
    exact Place.ext ((liesOver p).symm.trans (by rw [eq, liesOver]))
  have outside (q : Place K' F') (away : ∀ p, r p ≠ q) (p : Place K F) :
      q.toValuationSubring.comap (algebraMap F F') ≠ p.toValuationSubring :=
    fun eq => away p (unique p q eq).symm
  let T : Divisor K F →+ Divisor K' F' := Finsupp.mapDomain.addMonoidHom r
  have eq : D' = T D := by
    apply Finsupp.ext
    intro q
    by_cases h : q ∈ Set.range r
    · obtain ⟨p, rfl⟩ := h
      exact (hD'over _ p (liesOver p)).trans (Finsupp.mapDomain_apply_of_injective inj D p).symm
    · have away := outside q (fun p hp => h ⟨p, hp⟩)
      exact (hD'off q away).trans (Finsupp.mapDomain_of_notMem_range D q h).symm
  have constants : ConstantsAreBase K F := by
    obtain ⟨x, hx, finite⟩ := hfg
    exact constantsAreBase_of_isAlgClosed_of_transcendental x hx
  rw [eq] at hD'
  refine principal_of_span_sections T constants ?_ hD'
  intro E f hf
  exact lSpace_mapDomain_subset_span_image_lSpace_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen r order inj outside E hf

end AlgebraicCurve.Divisor
