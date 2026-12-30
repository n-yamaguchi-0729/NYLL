/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.HomogeneousLocalizationAwayFlatQuotientMkComp
public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

/-! # Flatness of the projective family determined by a Hilbert point

On each standard chart the map to the sections of the closed family is
surjective. Its kernel is the homogeneous localization of the equations,
so the ring calculation can use the chart's actual section map.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial HomogeneousLocalization CategoryTheory
open ProjSpace.HomogeneousChartSections

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type} [CommRing A] {n : ℕ} {h : ℕ → ℕ} (p : Point A n h)

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) A

private theorem chartFlat (i : Fin (n + 1)) {S : Type} [CommRing S]
    (v : Away 𝒜 (X i) →+* S) (onto : Function.Surjective v)
    (eq : RingHom.ker v = Ideal.span {x | ∃ d, ∃ F : ↥(𝒜 d), F.val ∈ p.I ∧ frac d F i = x}) :
    (v.comp (algebraMap A (Away 𝒜 (X i)))).Flat := by
  have flat := Away.flat_quotientMk_comp_of_forall_flat_piece 𝒜 p.I
    (fun a ha d => by
      change (DirectSum.decompose 𝒜 a d : MvPolynomial (Fin (n + 1)) A) ∈ p.I
      exact (MvPolynomial.decomposition.decompose'_apply a d).symm ▸ p.homogeneous a ha d)
    (fun d => by have := p.projective_piece d; infer_instance)
    (X i) (X_mem_one A n i)
  have kernel : RingHom.ker v = Ideal.span {x : Away 𝒜 (X i) |
      ∃ y : NumDenSameDeg 𝒜 (Submonoid.powers (X i)), y.num.val ∈ p.I ∧
        HomogeneousLocalization.mk y = x} := by
    rw [eq]
    apply congrArg Ideal.span
    ext x
    constructor
    · rintro ⟨d, F, mem, rfl⟩
      exact ⟨⟨d, F, ⟨X i ^ d, isHomogeneous_X_pow i d⟩, d, rfl⟩, mem, rfl⟩
    · rintro ⟨⟨d, F, ⟨g, hg⟩, power⟩, mem, rfl⟩
      obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp power
      by_cases z : (X i : MvPolynomial (Fin (n + 1)) A) ^ j = 0
      · have := HomogeneousLocalization.subsingleton 𝒜 (x := Submonoid.powers (X i)) ⟨j, z⟩
        exact ⟨d, F, mem, Subsingleton.elim _ _⟩
      · have same := DirectSum.degree_eq_of_mem_mem 𝒜 hg
          ((mem_homogeneousSubmodule j _).mpr (isHomogeneous_X_pow i j)) z
        subst j
        exact ⟨d, F, mem, rfl⟩
  have constants : (GradedRing.projZeroRingHom' 𝒜).comp
      (algebraMap A (MvPolynomial (Fin (n + 1)) A)) = (ProjSpace.grad0Equiv A n).toRingHom := by
    refine RingHom.ext fun a => Subtype.ext ?_
    rw [RingHom.comp_apply, GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
      MvPolynomial.algebraMap_eq, DirectSum.decompose_of_mem_same 𝒜
        ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ a))]
    rfl
  rw [← kernel, constants] at flat
  let e := RingHom.quotientKerEquivOfSurjective onto
  have he : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  exact flat.comp he

theorem Point.flat_comp_of_ideal_basicOpen_eq_span
    (n : ℕ) (A : Type) [CommRing A] (h : ℕ → ℕ) (p : Point A n h)
    (𝓘 : (Proj (homogeneousSubmodule (Fin (n + 1)) A)).IdealSheafData)
    (h𝓘 : ∀ i : Fin (n + 1),
        𝓘.ideal ⟨Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (homogeneousSubmodule (Fin (n + 1)) A) (X i)
            (X_mem_one A n i) one_pos⟩ =
        Ideal.span {s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ p.I ∧ s = Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) A) (X i)
            (frac d ⟨F, hF⟩ i)}) :
    Flat (𝓘.subschemeι ≫ ProjSpace.π A n) := by
  let D := homogeneousSubmodule (Fin (n + 1)) A
  let U := fun i => Proj.basicOpen D (X i)
  have cover : (⨆ i, 𝓘.subschemeι ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup]
    exact (congrArg (fun W => 𝓘.subschemeι ⁻¹ᵁ W)
      (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top A n)).trans
      (Scheme.Hom.preimage_top _)
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) _ cover fun i => ?_
  have affine : IsAffineOpen (U i) := Proj.isAffineOpen_basicOpen D (X i)
    (X_mem_one A n i) one_pos
  have pre := affine.preimage 𝓘.subschemeι
  let a := Proj.awayToSection D (X i)
  have bij : Function.Bijective a.hom := by
    have : IsIso a := by
      unfold a
      rw [← Proj.basicOpenIsoAway_hom D (X i) (X_mem_one A n i) one_pos]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso a
  let v := (𝓘.subschemeι.app (U i)).hom.comp a.hom
  have onto : Function.Surjective v :=
    (𝓘.subschemeι_app_surjective ⟨U i, affine⟩).comp bij.2
  have flat := chartFlat p i v onto (by
    unfold v
    rw [← RingHom.comap_ker, 𝓘.ker_subschemeι_app ⟨U i, affine⟩, h𝓘 i]
    refine Eq.trans (congrArg (Ideal.comap a.hom) ?_) (Ideal.comap_map_of_bijective _ bij)
    rw [Ideal.map_span]
    apply congrArg Ideal.span
    ext s
    constructor
    · rintro ⟨d, F, hF, mem, rfl⟩
      exact ⟨_, ⟨d, ⟨F, hF⟩, mem, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨d, F, mem, rfl⟩, rfl⟩
      exact ⟨d, F.val, F.property, mem, rfl⟩)
  have coeff : ((ProjSpace.π A n).appLE ⊤ (U i) le_top).hom.comp
      (Scheme.ΓSpecIso (.of A)).inv.hom = a.hom.comp (algebraMap A (Away D (X i))) :=
    RingHom.ext (map_appTop_π_eq_awayToSection_algebraMap A n i)
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{0}) := by
    rw [HasRingHomProperty.eq_affineLocally (P := @Flat) (Q := RingHom.Flat)]
    exact affineLocally_respectsIso RingHom.Flat RingHom.Flat.propertyIsLocal.respectsIso
  rw [← pre.isoSpec_hom_fromSpec, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso (P := @Flat), ← Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec 𝓘.subschemeι affine pre le_rfl,
    Scheme.Hom.appLE_eq_app, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec (ProjSpace.π A n) (isAffineOpen_top _) affine le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @Flat)]
  change RingHom.Flat ((𝓘.subschemeι.app (U i)).hom.comp
    (((ProjSpace.π A n).appLE ⊤ (U i) le_top).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom))
  rw [coeff]
  exact flat

end AlgebraicGeometry.HilbertFunctor
