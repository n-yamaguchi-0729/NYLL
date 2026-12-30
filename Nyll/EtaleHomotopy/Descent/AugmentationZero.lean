/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.WholeUnit
public import Nyll.EtaleHomotopy.Site.TransportDelta

/-!
# The degree-zero case of descent

The map in degree zero is the specified cohomological pullback induced
by the exact inverse image functor and the comparison on integers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy

open ExactTower.Comparison

variable {X Y : SimplicialObject Scheme.{u}}

/-- The cohomological pullback in degree zero is invertible whenever
the inverse image on maps from the constant integer sheaf is bijective. -/
theorem cohomologyPullback_zero_of_bijective (f : Y ⟶ X) (F : AbelianSheaf X)
    (h : Function.Bijective (fun a : (integerResolution X).obj 0 ⟶ F ↦ (inverseImage f).map a)) :
    IsIso ((cohomologyPullback f 0).app F) := by
  let L := inverseImage f
  let e := pullbackIntegers f
  let d := Iso.homCongr e.symm (Iso.refl (L.obj F))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply bijective_transport_zero.{u + 1} e.hom F
  convert d.bijective.comp h using 1
  exact funext fun a ↦ (congrArg (e.hom ≫ ·) (Category.comp_id (L.map a))).symm

namespace SimplicialHypercover

variable (U : SimplicialHypercover X) (F : AbelianSheaf X)

/-- The unit induces a quasi-isomorphism in degree zero on alternating cochains. -/
theorem augmentation_unit_zero :
    QuasiIsoAt (wholeCochainsMap ((siteAdjunction U.augmentation _).unit.app F)) 0 := by
  have h := U.augmentationCochains_zero F
  unfold augmentationCochains at h
  rw [HomologicalComplex.quasiIsoAt_unopFunctor_map_iff] at h
  unfold wholeCochainsMap
  rw [HomologicalComplex.quasiIsoAt_unopFunctor_map_iff, ← U.augmentationSections_unit F,
    Functor.map_comp]
  infer_instance

/-- Pullback along the diagonal augmentation preserves global sections. -/
theorem augmentation_pullback_zero : IsIso ((cohomologyPullback U.augmentation 0).app F) :=
  cohomologyPullback_zero_of_bijective U.augmentation F
    (inverseImage_bijective_of_unit_zero (f := U.augmentation) F
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) (U.augmentation_unit_zero F))

end SimplicialHypercover

end EtaleHomotopy
