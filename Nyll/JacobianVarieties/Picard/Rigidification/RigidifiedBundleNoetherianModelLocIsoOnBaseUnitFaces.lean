/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleFgSubalgebraPullbackProdStrModel
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleNoetherianModelFgSubalgebraModel

/-! # Noetherian models for rigidified bundles trivial on the unit faces -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem exists_isNoetherianRing_model_of_locIsoOnBase_unit_faces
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
    NoetherianCubeReduction (Nonempty (M.L ≅ 𝟙_ _)) := by
  apply Exists.elim (exists_fg_subalgebra_isPullback_prodStr_model L hA M)
  rintro B ⟨fg, X, g, group, _, properGroup, a, square, compatible, N, iso⟩
  exact exists_isNoetherianRing_model_of_fg_subalgebra_model_of_locIsoOnBase_unit_faces
    L M h₁ h₂ h₃ B fg X g group properGroup a square compatible N iso

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
