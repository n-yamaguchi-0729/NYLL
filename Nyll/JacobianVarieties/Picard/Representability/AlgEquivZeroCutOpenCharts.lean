/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Defs.Filter
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RelSubPicGlue
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafPicardZeroPresheafZariskiBijectiveSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SmoothPicardRepresentabilityAlgEquivZeroCut
public import Nyll.JacobianVarieties.Picard.Representability.SeparatedPicardRepresentabilityAlgEquivZeroCut

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

/-!
# Finite open atlases of the relative Picard functor

The projection of a chart is the first component of its universal section.
This identifies the maps used for descent of properties local on the source.
Compactness follows separately from the finite cover.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open Scheme.LocalRepresentabilityULift

namespace JacobianVarieties.Picard.Proofs.OpenChartRepresentation.LEG2Core

section glued
variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  (hG : Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
    (relSubPicPresheaf c ε (algEquivZeroCut c ε)))
  {ι : Type u} {X : ι → Scheme.{u}}
  (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal)
  (hf : ∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i))
  [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f)]

theorem toGlued_toBase (i : ι) :
    (glueData (F := relSubPicTotalSheaf hG) (f := f) hf).ι i ≫
      (gluedDesignation hG f hf).toBase = (uliftYonedaEquiv (f i)).1 := by
  let E := Scheme.LocalRepresentabilityULift.representableBy
    (F := relSubPicTotalSheaf hG) (f := f) hf
  let j := (glueData (F := relSubPicTotalSheaf hG) (f := f) hf).ι i
  have sectionEq : E.homEquiv j = uliftYonedaEquiv (f i) :=
    representableBy_ι (F := relSubPicTotalSheaf hG) (f := f) hf i
  exact (E.overTotal_homEquiv_fst j).symm.trans (congrArg Sigma.fst sectionEq)

private theorem descendOnAtlas (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    (charts : ∀ i, P (uliftYonedaEquiv (f i)).1) :
    P (gluedDesignation hG f hf).toBase := by
  let atlas := (glueData (F := relSubPicTotalSheaf hG) (f := f) hf).openCover
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (f := (gluedDesignation hG f hf).toBase) atlas).mpr
  intro i
  have restriction := toGlued_toBase hG f hf i
  exact (congrArg (fun g => P g) restriction).mpr (charts i)

include hG f hf in
theorem locallyOfFiniteType_gluedDesignation
    (hft : ∀ i, LocallyOfFiniteType (uliftYonedaEquiv (f i)).1) :
    LocallyOfFiniteType (gluedDesignation hG f hf).toBase := by
  let : IsZariskiLocalAtSource (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  exact descendOnAtlas hG f hf @LocallyOfFiniteType hft

theorem quasiCompact_gluedDesignation [Finite ι] [∀ i, CompactSpace (X i)] :
    QuasiCompact (gluedDesignation hG f hf).toBase := by
  let A := (glueData (F := relSubPicTotalSheaf hG) (f := f) hf).openCover
  let : CompactSpace (gluedDesignation hG f hf).P := by
    rw [gluedDesignation_P]
    let : Finite A.I₀ := ‹Finite ι›
    let : ∀ i, CompactSpace (A.X i) := ‹∀ i, CompactSpace (X i)›
    exact Scheme.OpenCover.compactSpace A
  exact quasiCompact_of_compactSpace _

end glued

end JacobianVarieties.Picard.Proofs.OpenChartRepresentation.LEG2Core

namespace AlgebraicGeometry.RelPicard

open _root_.JacobianVarieties.Picard.Proofs.OpenChartRepresentation.LEG2Core in
/-- Construct the representing scheme from finitely many open charts and bijective base sections. -/
theorem exists_representsRelSubPic_algEquivZeroCut_of_openCharts_of_bijective_sections
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c]
    (𝒱 : C.TwoAffineOpenCover)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    (hfib : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : (pullback c x).Modules), Scheme.Modules.IsInvertible L →
      IsAlgEquivZero (pullback.snd c x) L →
      ∀ s : 𝟙_ (pullback c x).Modules ⟶ L, s ≠ 0 → Nonempty (L ≅ 𝟙_ (pullback c x).Modules))
    {ι : Type u} [Finite ι] (X : ι → Scheme.{u}) [∀ i, CompactSpace (X i)]
    (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c
      ε)).overTotal)
    (hf : ∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i))
    (hft : ∀ i, LocallyOfFiniteType (uliftYonedaEquiv (f i)).1)
    (hsurj : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f)) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsSeparated D.toBase ∧ QuasiCompact D.toBase := by
  let := hsurj
  have sheaf :=
    isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections R c ε hH0
  let D := gluedDesignation sheaf f hf
  have represented : Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :=
    RepresentsRelSubPic.nonempty_gluedDesignation sheaf f hf
  let : LocallyOfFiniteType D.toBase := locallyOfFiniteType_gluedDesignation sheaf f hf hft
  refine ⟨D, represented, ?_, ?_, quasiCompact_gluedDesignation sheaf f hf⟩
  · exact represented.elim fun rep =>
      smooth_of_representsRelSubPic_algEquivZeroCut_of_twoAffineOpenCover R c 𝒱 ε D rep
  · exact represented.elim fun rep =>
      isSeparated_of_representsRelSubPic_algEquivZeroCut_of_bijective_sections
        R c 𝒱 ε hH0 hfib D rep

end AlgebraicGeometry.RelPicard
