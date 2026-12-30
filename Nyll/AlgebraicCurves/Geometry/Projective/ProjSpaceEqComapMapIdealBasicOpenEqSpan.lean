/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceMemMapIffAppAwayToSectionEqZero
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Extension of homogeneous ideals on the coordinate charts -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO_refl)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)

@[expose] public section

open CategoryTheory MvPolynomial
open AlgebraicCurves.Geometry.Projective.Proofs
open ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

open ChartSectionsBaseChange

theorem eq_comap_map_of_ideal_basicOpen_eq_span
    (n : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I)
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
                  den_mem := ⟨d, rfl⟩ }) })
    (𝓙 : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)).IdealSheafData)
    (h𝓙 : ∀ i : Fin (n + 1),
        𝓙.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B) (X i)
            (X_mem_one B n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) B) (hF : F.IsHomogeneous d),
          F ∈ I.map (MvPolynomial.map (algebraMap A B)) ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                    (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) }) :
    𝓙 = 𝓘.comap (ProjSpace.map A B n) := by
  let a := homogeneousSubmodule (Fin (n + 1)) A
  let b := homogeneousSubmodule (Fin (n + 1)) B
  let f := ProjSpace.map A B n
  let ψ := MvPolynomial.map (σ := Fin (n + 1)) (algebraMap A B)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun i => ⟨Proj.basicOpen b (X i),
      Proj.isAffineOpen_basicOpen b (X i) (X_mem_one B n i) one_pos⟩)
    (Proj.iSup_basicOpen_eq_top b (fun j => X j) (irrelevant_le_span_X B n)) fun i => ?_
  let U : (Proj a).affineOpens := ⟨Proj.basicOpen a (X i),
    Proj.isAffineOpen_basicOpen a (X i) (X_mem_one A n i) one_pos⟩
  let V : (Proj b).affineOpens := ⟨Proj.basicOpen b (X i),
    Proj.isAffineOpen_basicOpen b (X i) (X_mem_one B n i) one_pos⟩
  have h : V.val ≤ f ⁻¹ᵁ U.val := by
    change Proj.basicOpen b (X i) ≤ ProjSpace.map A B n ⁻¹ᵁ Proj.basicOpen a (X i)
    rw [ProjSpace.map_preimage_basicOpen_X]
  let ρ := (f.appLE U.val V.val h).hom
  let α := (Proj.awayToSection a (X i)).hom.comp (dehom A i).toRingHom
  let β := (Proj.awayToSection b (X i)).hom.comp (dehom B i).toRingHom
  have natural (G : MvPolynomial (Fin (n + 1)) A) : ρ (α G) = β (ψ G) := by
    have comm := restrictFun_app_pullAway (𝟙 (Proj a)) B (𝟙 (Proj b)) f
      (by rw [Category.id_comp, Category.comp_id]) i (dehom A i G) (W' := V.val) h le_rfl
    erw [rO_refl] at comm
    erw [Scheme.Hom.id_app, toB_dehom] at comm
    exact comm
  change 𝓙.ideal V = (𝓘.comap f).ideal V
  rw [Stacks.IdealSheaf.ideal_comap_appLE 𝓘 f U V h]
  change 𝓙.ideal V = (𝓘.ideal U).map ρ
  have source (G : MvPolynomial (Fin (n + 1)) A) (hg : G ∈ I) : α G ∈ 𝓘.ideal U := by
    rw [show 𝓘.ideal U = _ from h𝓘 i, ← sum_homogeneousComponent G, map_sum]
    refine Ideal.sum_mem _ fun q _ => Ideal.subset_span ?_
    have hq := homogeneousComponent_isHomogeneous q G
    exact ⟨q, _, hq, hI G hg q, congrArg (Proj.awayToSection a (X i)) (dehom_eq_frac i hq)⟩
  apply le_antisymm
  · have bound : I.map ψ ≤ ((𝓘.ideal U).map ρ).comap β := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro G hg
      change β (ψ G) ∈ (𝓘.ideal U).map ρ
      rw [← natural]
      exact Ideal.mem_map_of_mem ρ (source G hg)
    rw [show 𝓙.ideal V = _ from h𝓙 i]
    apply Ideal.span_le.mpr
    rintro _ ⟨q, G, hq, hg, rfl⟩
    have mem : Proj.awayToSection b (X i) (dehom B i G) ∈ (𝓘.ideal U).map ρ := bound hg
    rw [dehom_eq_frac i hq] at mem
    exact mem
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [show 𝓘.ideal U = _ from h𝓘 i, show 𝓙.ideal V = _ from h𝓙 i]
    apply Ideal.span_le.mpr
    rintro _ ⟨q, G, hq, hg, rfl⟩
    erw [Ideal.mem_comap]
    apply Ideal.subset_span
    refine ⟨q, ψ G, hq.map (algebraMap A B), Ideal.mem_map_of_mem ψ hg, ?_⟩
    have eq := natural G
    unfold α β ψ at eq
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      dehom_eq_frac i hq, dehom_eq_frac i (hq.map (algebraMap A B))] at eq
    exact eq

end AlgebraicGeometry.ProjSpace
