/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleClosedImmersionFinitePresentationIff
public import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.OpenImmersionMonoLiftIsArtinianRingIsLocallyNoetherian
public import Nyll.SchemeTheory.Morphisms.SectionRigidity
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundlePullbackIsoUnit
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundlePullbackOneIsoUnit
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeProduct

/-! # Triviality on the unit faces over a Noetherian ring -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- For a closed locus containing a section, lifting membership suffices. The
compatibility of actual lifts then follows from the monomorphism property. -/
theorem fullClosedLocus {S X Z : Scheme.{0}} (f : X ⟶ S) [IsLocallyNoetherian X]
    (conn : ∀ s : S, _root_.IsConnected (f.base ⁻¹' {s}))
    (e : S ⟶ X) («over» : e ≫ f = 𝟙 S)
    (i : Z ⟶ X) [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    (point : ∃ z : S ⟶ Z, z ≫ i = e)
    (stable : ∀ (B A : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      [CommRing A] [Nontrivial A] (p : B →+* A), Function.Surjective p →
      RingHom.ker p * IsLocalRing.maximalIdeal B = ⊥ → ∀ s : Spec (.of B) ⟶ X,
      (∃ z : Spec (.of A) ⟶ Z, z ≫ i = Spec.map (CommRingCat.ofHom p) ≫ s) →
        ∃ w : Spec (.of B) ⟶ Z, w ≫ i = s) : IsIso i := by
  have : IsOpenImmersion i := by
    apply isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian
    intro B A _ _ _ _ _ p onto small s z hz
    obtain ⟨w, hw⟩ := stable B A p onto small s ⟨z, hz⟩
    exact ⟨w, hw, (cancel_mono i).mp (by rw [Category.assoc, hw, hz])⟩
  exact isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres
    f conn e «over» i point

theorem nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing
    {S : Type} [CommRing S] [IsNoetherianRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f)
    (h₁ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (L.one (prodStr f f)).val (pullback.fst f f) (by rw [(L.one _).property]))
          (pullback.snd f f)
          (by
            rw [pullback.lift_fst_assoc, (L.one _).property]
            exact pullback.condition))).obj M.L) (𝟙_ _))
    (h₂ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift
          (pullback.lift (pullback.fst f f) (L.one (prodStr f f)).val (by rw [(L.one _).property]))
          (pullback.snd f f)
          (by rw [pullback.lift_fst_assoc]; exact pullback.condition))).obj M.L) (𝟙_ _))
    (h₃ : LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback
        (pullback.lift (𝟙 _) (L.one (prodStr f f)).val
          (by rw [Category.id_comp, (L.one _).property]))).obj M.L) (𝟙_ _)) :
    Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := prodStr f f) (ε := (L.prod L).one (𝟙 (Spec
      (CommRingCat.of S)))) f).L) := by
  have : Smooth f := hA.smooth
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Z, i, closed, fp, detects⟩ :=
    exists_isClosedImmersion_locallyOfFinitePresentation_forall_iff_of_locallyOfFinitePresentation
      (L.prod L) (hA.prodStr_commRing hA) f M
  let e := L.one (𝟙 (Spec (.of S)))
  have point := (detects _ e).mp
    (nonempty_pullbackAlong_one_iso_unit_of_locIsoOnBase_face L hA M h₃)
  have : IsIso i := by
    apply fullClosedLocus f hA.connectedFibres e.val e.property i point
    intro B D _ _ _ _ _ p onto small s past
    have earlier := (detects _ (⟨Spec.map (CommRingCat.ofHom p) ≫ s, rfl⟩ :
      SchemeHomOver ((Spec.map (CommRingCat.ofHom p) ≫ s) ≫ f) f)).mpr past
    exact (detects (s ≫ f) ⟨s, rfl⟩).mp
      (nonempty_pullbackAlong_iso_unit_of_smallExtension_of_locIsoOnBase_faces
        L hA M h₁ h₂ B D p onto small s earlier)
  exact ((detects f ⟨𝟙 A, Category.id_comp f⟩).mpr ⟨inv i, IsIso.inv_hom_id i⟩).map
    fun trivial => M.pullbackAlongIdIso.symm ≪≫ trivial

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
