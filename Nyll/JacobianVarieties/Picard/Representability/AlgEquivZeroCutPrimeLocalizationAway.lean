/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Sets.Opens
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RelSubPicGlue
public import Nyll.SchemeTheory.LocalGeometry.OverTotalOpenChart
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafPicardZeroPresheafZariskiBijectiveSections
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothSeparatedQuasiCompactSurjectiveGeometricallyConnected

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange

/-!
# Picard schemes over a principal open cover

The local models supply charts for the total presheaf. Lift each restricted
section in the corresponding chart and use uniqueness of representing objects
to compare the resulting scheme with each original model.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.RelPicard
  AlgebraicGeometry.SmoothProperCurve NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Picard.Proofs.LocalizedRepresentation.N11

/-- Restrict a represented functor by the pullback adjunction over the base. -/
noncomputable def representableByPullback {S U : Scheme.{u}} (j : U ⟶ S)
    (G : (Over S)ᵒᵖ ⥤ Type (u + 1))
    {Z : Over S} (e : G.RepresentableBy Z) :
    ((Over.map j).op ⋙ G).RepresentableBy ((Over.pullback j).obj Z) :=
  by
    let A := (Over.mapPullbackAdj j).representableBy Z
    let α := Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} G Z e
    let β := Functor.isoWhiskerLeft (Over.map j).op α
    let γ := Functor.associator (Over.map j).op (yoneda.obj Z) uliftFunctor.{u + 1}
    exact (Functor.representableByUliftFunctorEquiv.{u + 1}.symm A).ofIso (γ ≪≫ β)

theorem app_eq {X : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)}
    (τ : uliftYoneda.{u + 1}.obj X ⟶ F)
    (Z : Scheme.{u}ᵒᵖ) (a : (uliftYoneda.{u + 1}.obj X).obj Z) :
    τ.app Z a = uliftYonedaEquiv (uliftYoneda.{u + 1}.map a.down ≫ τ) := by
  symm
  rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]

private theorem coverByCharts {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ Type (u + 1))
    {ι : Type u} {U X : ι → Scheme.{u}} (j : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (j i)]
    (cover : ∀ s : S, ∃ i, s ∈ Set.range (j i).base)
    (φ : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)
    (lift : ∀ i, ∀ {T : Scheme.{u}} (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      Set.range ((uliftYonedaEquiv x).1).base ⊆ Set.range (j i).base →
      ∃ ψ : T ⟶ X i, uliftYoneda.{u + 1}.map ψ ≫ φ i = x) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc φ) := by
  constructor
  intro T a
  let V (i : ι) := a.1 ⁻¹ᵁ (j i).opensRange
  have covers : TopologicalSpace.IsOpenCover V := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro t _
    obtain ⟨i, hit⟩ := cover (a.1.base t)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    change a.1.base t ∈ ((j i).opensRange : Set S)
    rw [Scheme.Hom.coe_opensRange]
    exact hit
  refine GrothendieckTopology.superset_covering _ ?_
    (T.openCoverOfIsOpenCover V covers).mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  change ι at i
  let b := G.overTotal.map (V i).ι.op a
  let x : uliftYoneda.{u + 1}.obj (V i).toScheme ⟶ G.overTotal := uliftYonedaEquiv.symm b
  have eval : uliftYonedaEquiv x = b := Equiv.apply_symm_apply _ _
  have inside : Set.range ((uliftYonedaEquiv x).1).base ⊆ Set.range (j i).base := by
    rw [eval, ← Scheme.Hom.coe_opensRange (j i)]
    exact Set.range_subset_iff.mpr fun t => t.property
  obtain ⟨ψ, eq⟩ := lift i x inside
  refine ⟨(Limits.Sigma.ι (fun k => uliftYoneda.{u + 1}.obj (X k)) i).app _ ⟨ψ⟩, ?_⟩
  change (Limits.Sigma.ι _ i ≫ Limits.Sigma.desc φ).app _ ⟨ψ⟩ = b
  rw [Limits.Sigma.ι_comp_desc, app_eq]
  exact (congrArg uliftYonedaEquiv eq).trans eval

end JacobianVarieties.Picard.Proofs.LocalizedRepresentation.N11

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.LocalizedRepresentation.N11

/-- Representations over a covering family of localizations glue to a global
Picard representation. -/
theorem exists_representsRelSubPic_algEquivZeroCut_of_forall_prime_exists_localizationAway
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    (hloc : ∀ 𝔭 : PrimeSpectrum R, ∃ (f : R) (_ : f ∉ 𝔭.asIdeal)
      (D' : RelativePic0Designation (Localization.Away f) (SmoothProperCurve.baseChange R c
        (Localization.Away f))),
      Nonempty (RepresentsRelSubPic (SmoothProperCurve.baseChange R c (Localization.Away f))
          (sectionBaseChange (Localization.Away f) ε)
          (algEquivZeroCut (SmoothProperCurve.baseChange R c (Localization.Away f))
            (sectionBaseChange (Localization.Away f) ε)) D') ∧
        Smooth D'.toBase ∧ IsSeparated D'.toBase ∧ QuasiCompact D'.toBase ∧
        Surjective D'.toBase ∧ GeometricallyConnected D'.toBase) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsSeparated D.toBase ∧ QuasiCompact D.toBase ∧
        Surjective D.toBase ∧ GeometricallyConnected D.toBase := by
  classical
  choose f avoids D data using hloc
  let G := relSubPicPresheaf c ε (algEquivZeroCut c ε)
  let A (p : PrimeSpectrum R) := Localization.Away (f p)
  let j (p : PrimeSpectrum R) := specMap R (A p)
  have : ∀ p, IsOpenImmersion (j p) := fun p => IsOpenImmersion.of_isLocalization (f p)
  have covered (p : Spec (CommRingCat.of R)) : ∃ i, p ∈ Set.range (j i).base := by
    refine ⟨p, ?_⟩
    have hit : p ∈ (PrimeSpectrum.basicOpen (f p) : Set (PrimeSpectrum R)) := avoids p
    rw [← PrimeSpectrum.localization_away_comap_range (A p) (f p)] at hit
    exact hit
  let localRep (p : PrimeSpectrum R) :
      ((Over.map (j p)).op ⋙ G).RepresentableBy (Over.mk (D p).toBase) :=
    BaseChange.representableByRestrict c ε (A p) (Classical.choice (data p).1)
  choose φ _projection opened lifts using fun p =>
    Functor.exists_overTotal_chart_relative_isOpenImmersion_of_representableBy_over_map
      (j p) G (D p).toBase (localRep p)
  have atlas : ∀ p, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (φ p) := opened
  let := coverByCharts G j covered φ lifts
  have sheaf :=
    isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections R c ε hH0
  let Y := gluedDesignation sheaf φ atlas
  obtain ⟨rep⟩ := RepresentsRelSubPic.nonempty_gluedDesignation sheaf φ atlas
  have span : Ideal.span (Set.range f) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    exact top_unique fun p _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨p, avoids p⟩
  refine ⟨Y, ⟨rep⟩,
    smooth_and_isSeparated_and_quasiCompact_and_surjective_and_geometricallyConnected_of_span_eq_top
      Y.toBase f span ?_⟩
  intro p
  let iso := Functor.RepresentableBy.uniqueUpToIso
    (representableByPullback (j p) G rep.representableBy) (localRep p)
  let comparison := (Over.forget _).mapIso iso
  have triangle : comparison.hom ≫ (D p).toBase = pullback.snd Y.toBase (j p) := Over.w iso.hom
  have transport (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P (D p).toBase) :
      P (pullback.snd Y.toBase (j p)) := by
    rw [← triangle]
    exact (MorphismProperty.cancel_left_of_respectsIso P comparison.hom _).mpr h
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth.{u})
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @QuasiCompact.{u})
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
  obtain ⟨sm, sep, qc, sur, conn⟩ := (data p).2
  exact ⟨transport @Smooth sm, transport @IsSeparated sep, transport @QuasiCompact qc,
    transport @Surjective sur, transport @GeometricallyConnected conn⟩

end AlgebraicGeometry.RelPicard
