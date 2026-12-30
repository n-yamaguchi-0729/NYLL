/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.FinitePresentation
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceMemMapIffAppAwayToSectionEqZero
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Finite presentation via the dehomogenized ideal -/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)

@[expose] public section

open CategoryTheory MvPolynomial TopologicalSpace
open AlgebraicCurves.Geometry.Projective.Proofs
open ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

theorem ProjSpace.locallyOfFinitePresentation_comp_of_fg_of_ideal_basicOpen_eq_span
    (n : ℕ) (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) (hfg : I.FG)
    (𝓘 : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).IdealSheafData)
    (h𝓘 : ∀ i : Fin (n + 1),
        𝓘.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)
            (X_mem_one A n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                    (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) :
    LocallyOfFinitePresentation (𝓘.subschemeι ≫ ProjSpace.π A n) := by
  classical
  have : LocallyOfFinitePresentation 𝓘.subschemeι := by
    have localize :=
      (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).1
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation) localize]
    intro z
    let grading := homogeneousSubmodule (Fin (n + 1)) A
    have cover := Proj.iSup_basicOpen_eq_top grading _ (irrelevant_le_span_X A n)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover.ge
      (show 𝓘.subschemeι z ∈ (⊤ : (Proj grading).Opens) from trivial))
    let U : (Proj grading).affineOpens := ⟨Proj.basicOpen grading (X i),
      Proj.isAffineOpen_basicOpen grading (X i) (X_mem_one A n i) one_pos⟩
    refine ⟨U, ⟨_, U.property.preimage 𝓘.subschemeι⟩, hi, le_rfl, ?_⟩
    rw [Scheme.Hom.appLE_eq_app]
    apply RingHom.FinitePresentation.of_surjective _ (𝓘.subschemeι_app_surjective U)
    rw [𝓘.ker_subschemeι_app U]
    let φ := (Proj.awayToSection grading (X i)).hom.comp (dehom A i).toRingHom
    have chart : 𝓘.ideal U = I.map φ := by
      rw [show 𝓘.ideal U = _ from h𝓘 i]
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨q, G, hG, mem, rfl⟩
        have h := Ideal.mem_map_of_mem φ mem
        change Proj.awayToSection grading (X i) (dehom A i G) ∈ I.map φ at h
        rw [dehom_eq_frac i hG] at h
        exact h
      · apply Ideal.map_le_iff_le_comap.mpr
        intro G mem
        rw [Ideal.mem_comap, ← sum_homogeneousComponent G, map_sum]
        refine Ideal.sum_mem _ fun q _ => Ideal.subset_span ?_
        have hg := homogeneousComponent_isHomogeneous q G
        refine ⟨q, _, hg, hI G mem q, ?_⟩
        exact congrArg (Proj.awayToSection grading (X i)) (dehom_eq_frac i hg)
    obtain ⟨s, hs⟩ := hfg
    rw [chart, ← hs, Ideal.map_span]
    exact ⟨s.image φ, by rw [Finset.coe_image]⟩
  infer_instance

end AlgebraicGeometry
