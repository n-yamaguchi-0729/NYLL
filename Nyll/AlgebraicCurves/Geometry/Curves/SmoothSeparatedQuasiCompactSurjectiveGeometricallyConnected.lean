/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Cover.Open

/-!
# Gluing morphism properties over principal opens
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyConnectedGluing

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PropLoc

scoped instance isZariskiLocalAtTarget_geometricallyConnected :
    IsZariskiLocalAtTarget @GeometricallyConnected :=
  MorphismProperty.IsLocalAtTarget.mk_of_isStableUnderBaseChange fun _ cover h =>
    ⟨(geometrically (ConnectedSpace ·)).of_zeroHypercover_target cover
      (fun i => (h i).geometrically_connectedSpace)⟩

theorem of_span_eq_top (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R))
    {ι : Type u} (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i : ι,
      P (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f i))))))) :
    P g :=
  P.of_zeroHypercover_target
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of R) f hf).openCover h

end PropLoc

end AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyConnectedGluing

namespace AlgebraicGeometry

open _root_.AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyConnectedGluing
universe u
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

/-- These five morphism properties glue across a principal-open cover of the target. -/
theorem
  smooth_and_isSeparated_and_quasiCompact_and_surjective_and_geometricallyConnected_of_span_eq_top
    {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R))
    {ι : Type u} (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i : ι,
      Smooth (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f
        i)))))) ∧
      IsSeparated (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f
        i)))))) ∧
      QuasiCompact (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f
        i)))))) ∧
      Surjective (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f
        i)))))) ∧
      GeometricallyConnected (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R
        (Localization.Away (f i))))))) :
    Smooth g ∧ IsSeparated g ∧ QuasiCompact g ∧ Surjective g ∧ GeometricallyConnected g := by
  let : IsZariskiLocalAtTarget (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
    PropLoc.isZariskiLocalAtTarget_geometricallyConnected
  let : IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Smooth)
  let : IsZariskiLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  let P : MorphismProperty Scheme.{u} :=
    @Smooth ⊓ (@IsSeparated ⊓ (@QuasiCompact ⊓ (@Surjective ⊓ @GeometricallyConnected)))
  let : IsZariskiLocalAtTarget P := by
    refine @MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ ‹IsZariskiLocalAtTarget @Smooth› ?_
    refine @MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ inferInstance ?_
    refine @MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ ‹IsZariskiLocalAtTarget @QuasiCompact› ?_
    exact @MorphismProperty.IsLocalAtTarget.inf _ _ _ _ _ inferInstance
      ‹IsZariskiLocalAtTarget @GeometricallyConnected›
  exact PropLoc.of_span_eq_top P g f hf h

end AlgebraicGeometry
end ProofImplementation
