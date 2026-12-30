/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.MapMemPolarDifferentials
public import Nyll.AlgebraicCurves.Differentials.Regular.MemSpanImagePolarDifferentials

/-! # Polar spaces after extension of constants -/

public section

namespace AlgebraicCurve

/-- Changing the field of constants commutes with taking the space of
differentials with at most simple poles over a prescribed set. -/
theorem polarDifferentials_eq_span_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K' F']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (hdK : ∀ v : Place K F, v.DCoordGenerates) (hdK' : ∀ w : Place K' F', w.DCoordGenerates)
    (S : Set (Place K F)) :
    polarDifferentials K' F'
      {w : Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
        v.toValuationSubring} =
      Submodule.span K' (KaehlerDifferential.map K K' F F' ''
        (polarDifferentials K F S : Set Ω[F⁄K])) := by
  apply le_antisymm
  · intro η hη
    exact mem_span_image_polarDifferentials_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen hdK hdK' S η hη
  · apply Submodule.span_le.mpr
    rintro _ ⟨ω, hω, rfl⟩
    exact map_mem_polarDifferentials_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen hdK hdK' S ω hω

theorem map_mem_polarDifferentials_and_mem_span_image_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K' F']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (hdK : ∀ v : Place K F, v.DCoordGenerates) (hdK' : ∀ w : Place K' F', w.DCoordGenerates)
    (S : Set (Place K F)) :
    (∀ ω ∈ polarDifferentials K F S,
        KaehlerDifferential.map K K' F F' ω ∈ polarDifferentials K' F'
          {w : Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
            v.toValuationSubring}) ∧
    (∀ η ∈ polarDifferentials K' F'
          {w : Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
            v.toValuationSubring},
        η ∈ Submodule.span K'
          (KaehlerDifferential.map K K' F F' '' (polarDifferentials K F S : Set (Ω[F⁄K])))) := by
  rw [polarDifferentials_eq_span_of_constantFieldExtension K F K' F' hfg hfg' hgen hdK hdK' S]
  exact ⟨fun ω hω => Submodule.subset_span ⟨ω, hω, rfl⟩, fun _ h => h⟩

end AlgebraicCurve
