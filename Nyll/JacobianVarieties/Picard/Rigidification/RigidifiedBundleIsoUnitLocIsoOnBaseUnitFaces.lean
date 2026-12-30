/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Category
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleIsoUnitLocIsoOnBaseUnitFacesNoetherian
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleNoetherianModelLocIsoOnBaseUnitFaces

/-! # Triviality on the unit faces by Noetherian descent -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem NoetherianCubeReduction.resolve {P : Prop} (model : NoetherianCubeReduction P) : P := by
  rcases model with ⟨R, ring, noeth, X, g, group, abelian, N, left, right, last, conclude⟩
  apply conclude
  exact nonempty_iso_unit_of_locIsoOnBase_unit_faces_of_isNoetherianRing
    group abelian N left right last

theorem nonempty_iso_unit_of_locIsoOnBase_unit_faces
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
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
      (CommRingCat.of S)))) f).L) :=
  NoetherianCubeReduction.resolve
    (exists_isNoetherianRing_model_of_locIsoOnBase_unit_faces L hA M h₁ h₂ h₃)

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
