/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.Ideal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackOpenCover
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleIsoUnitIffOpenCover
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleClosedImmersionIffLocallyIsoOverUnit

/-! # The closed locus of trivializations of a rigidified line bundle -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

section

variable {R : Type} [CommRing R] {A X : Scheme.{0}} {f : A ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) f} {g : X ⟶ Spec (.of R)}
  (M : RigidifiedLineBundle f ε g)

/-- The bundle pulled back along `k` is isomorphic to the unit bundle. -/
def trivialAt {T : Scheme.{0}} (k : T ⟶ X) : Prop :=
  Nonempty ((M.pullbackAlong (⟨k, rfl⟩ : SchemeHomOver (k ≫ g) g)).L ≅
    (unit (c := f) (ε := ε) (k ≫ g)).L)

theorem trivialAt_iff {T : Scheme.{0}} {t : T ⟶ Spec (.of R)}
    (k : T ⟶ X) (w : k ≫ g = t) :
    M.trivialAt k ↔ Nonempty ((M.pullbackAlong (⟨k, w⟩ : SchemeHomOver t g)).L ≅
      (unit (c := f) (ε := ε) t).L) := by
  subst t
  rfl

theorem trivialAt_comp {T B : Scheme.{0}} (k : T ⟶ X) (v : B ⟶ T)
    (h : M.trivialAt k) : M.trivialAt (v ≫ k) := by
  apply (M.trivialAt_iff (v ≫ k) (Category.assoc v k g)).mpr
  unfold trivialAt at h
  let r : SchemeHomOver (k ≫ g) g := ⟨k, rfl⟩
  let s : SchemeHomOver (v ≫ k ≫ g) (k ≫ g) := ⟨v, rfl⟩
  exact h.map fun e => (M.pullbackAlongPullbackAlongIso r s).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd f s)).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

end

/-- Use a single descent construction for the ordinary and finitely presented loci. -/
private theorem closedLocus
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (.of R)) (M : RigidifiedLineBundle f (L.one (𝟙 _)) g)
    (fp : Prop)
    (charts : ∀ U : X.affineOpens, ∃ Z : Over (U.val : Scheme.{0}),
      IsClosedImmersion Z.hom ∧ (fp → LocallyOfFinitePresentation Z.hom) ∧
        ∀ {T : Scheme.{0}} (k : T ⟶ (U.val : Scheme.{0})),
          M.trivialAt (k ≫ U.val.ι) ↔ ∃ z : T ⟶ Z.left, z ≫ Z.hom = k) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι ∧ (fp → LocallyOfFinitePresentation ι) ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) (ψ : SchemeHomOver t g),
        Nonempty ((M.pullbackAlong ψ).L ≅ (unit (c := f) (ε := L.one (𝟙 _)) t).L) ↔
          ∃ z : T ⟶ Z, z ≫ ι = ψ.val := by
  classical
  choose W closed finite test using charts
  let C := X.openCoverOfIsOpenCover (fun U : X.affineOpens => U.val) (iSup_affineOpens_eq_top X)
  have descent {T : Scheme.{0}} (k : T ⟶ X) (D : T.OpenCover)
      (h : ∀ i, M.trivialAt (D.f i ≫ k)) : M.trivialAt k := by
    refine (nonempty_iso_unit_iff_forall_openCover L hA g M (k ≫ g) ⟨k, rfl⟩ D).mpr fun i => ?_
    exact (M.trivialAt_iff (D.f i ≫ k) (Category.assoc _ _ _)).mp (h i)
  obtain ⟨Z, cl, spec, localIso⟩ := @Scheme.closedRepresentative X
    (fun {_} k => M.trivialAt k) (fun {_ _} k v => M.trivialAt_comp k v)
    (fun {_} k D => descent k D) C W closed (fun i {_} k => test i k)
  refine ⟨Z.left, Z.hom, cl, fun hp => ?_, ?_⟩
  · have : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget _
    apply IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFinitePresentation) C
    intro i
    obtain ⟨e⟩ := localIso i
    have : IsIso e.hom.left := ((Over.forget (C.X i)).mapIso e).isIso_hom
    change LocallyOfFinitePresentation ((Over.pullback (C.f i)).obj Z).hom
    rw [← Over.w e.hom]
    have : IsOpenImmersion e.hom.left := IsOpenImmersion.of_isIso _
    exact @locallyOfFinitePresentation_comp _ _ _ e.hom.left (W i).hom
      (locallyOfFinitePresentation_of_isOpenImmersion _) (finite i hp)
  · rintro T t ⟨k, rfl⟩
    exact (spec k).symm

theorem exists_isClosedImmersion_iff_of_forall_affineOpens_chart
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g)
    (hloc : ∀ U : X.affineOpens, ∃ (ZU : Scheme.{0}) (ιU : ZU ⟶ ((U : X.Opens) : Scheme.{0})),
      IsClosedImmersion ιU ∧
        ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψU : T ⟶ ((U : X.Opens) : Scheme.{0}))
          (hψ : (ψU ≫ (U : X.Opens).ι) ≫ g = t),
          (Nonempty ((M.pullbackAlong (⟨ψU ≫ (U : X.Opens).ι, hψ⟩ : SchemeHomOver t g)).L ≅
              (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
            ∃ ψ₀ : T ⟶ ZU, ψ₀ ≫ ιU = ψU)) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver t g),
        Nonempty ((M.pullbackAlong ψ).L ≅
            (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
          ∃ ψ₀ : T ⟶ Z, ψ₀ ≫ ι = ψ.val := by
    obtain ⟨Z, i, cl, -, spec⟩ := closedLocus L hA g M False (fun U => by
      obtain ⟨B, j, hj, test⟩ := hloc U
      exact ⟨Over.mk j, hj, False.elim, fun k => test _ k rfl⟩)
    exact ⟨Z, i, cl, fun t p => spec t p⟩

theorem exists_isClosedImmersion_lfp_iff_of_forall_affineOpens_chart
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g)
    (hloc : ∀ U : X.affineOpens, ∃ (ZU : Scheme.{0}) (ιU : ZU ⟶ ((U : X.Opens) : Scheme.{0})),
        IsClosedImmersion ιU ∧ LocallyOfFinitePresentation ιU ∧
        ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψU : T ⟶ ((U : X.Opens) : Scheme.{0}))
          (hψ : (ψU ≫ (U : X.Opens).ι) ≫ g = t),
          (Nonempty ((M.pullbackAlong (⟨ψU ≫ (U : X.Opens).ι, hψ⟩ : SchemeHomOver t g)).L ≅
              (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
            ∃ ψ₀ : T ⟶ ZU, ψ₀ ≫ ιU = ψU)) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver t g),
        Nonempty ((M.pullbackAlong ψ).L ≅
            (RigidifiedLineBundle.unit (c := f) (ε := L.one (𝟙 (Spec (CommRingCat.of R)))) t).L) ↔
          ∃ ψ₀ : T ⟶ Z, ψ₀ ≫ ι = ψ.val := by
    obtain ⟨Z, i, cl, fp, spec⟩ := closedLocus L hA g M True (fun U => by
      obtain ⟨B, j, hj, lfp, test⟩ := hloc U
      exact ⟨Over.mk j, hj, fun _ => lfp, fun k => test _ k rfl⟩)
    exact ⟨Z, i, cl, fp trivial, fun t p => spec t p⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
