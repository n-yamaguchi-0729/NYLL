/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqConstantExtensionAlgClosed

/-! # Invariance of canonical genus under extension of algebraically closed constants -/

public section

namespace AlgebraicCurve

theorem genus_eq_of_constantFieldExtension_of_isAlgClosed (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    [IsCurveOver K' F'] [HasCanonicalDivisor (K := K') (F := F')]
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    genus K' F' = genus K F := by
  obtain ⟨x, tr, fin⟩ := id hfg
  obtain ⟨y, tr', fin'⟩ := id hfg'
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional tr fin
  have : Algebra.EssFiniteType K' F' :=
    essFiniteType_of_transcendental_of_finiteDimensional tr' fin'
  rw [genus_eq_genusFF_of_essFiniteType, genus_eq_genusFF_of_essFiniteType]
  exact genusFF_eq_of_constantFieldExtension_of_isAlgClosed K F K' F' hfg hfg' hgen

end AlgebraicCurve
