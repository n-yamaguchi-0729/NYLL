/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.Functor
public import Nyll.EtaleHomotopy.TopologicalType.ConstantTarget

/-!
# The map to the simplicial set of components of the base

We construct the augmentation after any functor of simplicial sets. Its
naturality follows from the augmentation square of each strict representative.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y : P.Base} {C : Type v} [Category.{w} C]

/-- The comparison maps of a simplicial-set valued invariant, one for each hypercover. -/
def comparisonLegs (F : SSet.{u} ⥤ C) (X : P.Base) :
    (HRR.diagram X ⋙ F) ⟶ (Functor.const _).obj (F.obj (components.obj X.obj)) where
  app U := (components ⋙ F).map (HRR.ordinary X U).augmentation
  naturality U V i := by
    have e : HRR.diagonalMap (HRR.overId i) ≫ (HRR.ordinary X V).augmentation =
        (HRR.ordinary X U).augmentation :=
      (HRR.diagonalMap_augmentation (HRR.overId i)).trans (Category.comp_id _)
    exact ((components ⋙ F).map_comp _ _).symm.trans
      ((congrArg (components ⋙ F).map e).trans (Category.comp_id _).symm)

/-- Natural comparison square from an arbitrary morphism of hypercovers over `f`. -/
theorem stageMap_comparisonLegs (F : SSet.{u} ⥤ C) {f : X.obj ⟶ Y.obj}
    {U : HRR P X.obj} {V : HRR P Y.obj} (φ : U.OverHom V f) :
    F.map (HRR.stageMap φ) ≫ (comparisonLegs F Y).app V =
      (comparisonLegs F X).app U ≫ F.map (components.map f) :=
  ((components ⋙ F).map_comp (HRR.diagonalMap φ) (HRR.ordinary Y V).augmentation).symm.trans
    ((congrArg (components ⋙ F).map (HRR.diagonalMap_augmentation φ)).trans
      ((components ⋙ F).map_comp (HRR.ordinary X U).augmentation f))

/-- Compare the pro-object obtained by applying `F` to the étale type with its value
on the components of the base. -/
def etaleTypeComparison (P : PointFamily.{u}) (F : SSet.{u} ⥤ C) :
    etaleTopologicalType P ⋙ Pro.map F ⟶
      P.forgetBase ⋙ components ⋙ F ⋙ Pro.const C where
  app X := Pro.coconeMap (X := (Pro.map F).obj (etaleType X)) (comparisonLegs F X)
  naturality X Y f := by
    exact Pro.strict_coconeMap (X := (Pro.map F).obj (etaleType X))
      (Y := (Pro.map F).obj (etaleType Y)) (comparisonLegs F X) (comparisonLegs F Y)
      (HRR.baseChange P f.hom) (Functor.whiskerRight (etaleTypeStrictMap f).map F)
      (F.map (components.map f.hom)) (fun V =>
        stageMap_comparisonLegs (X := X) (Y := Y) F (HRR.pullMap f.hom V))

/-- The natural augmentation to the constant system on the simplicial set of
components of the base. -/
def etaleTypeAugmentation (P : PointFamily.{u}) :
    etaleTopologicalType P ⟶ P.forgetBase ⋙ components ⋙ Pro.const SSet.{u} :=
  etaleTypeComparison P (𝟭 _)

/-- A comparison which is an isomorphism on each hypercover is an isomorphism of
pro-objects. -/
theorem isIso_etaleTypeComparison (F : SSet.{u} ⥤ C) (X : P.Base)
    (h : ∀ U : HRR P X.obj, IsIso ((comparisonLegs F X).app U)) :
    IsIso ((etaleTypeComparison P F).app X) :=
  @Pro.isIso_coconeMap C _ ((Pro.map F).obj (etaleType X)) _ (comparisonLegs F X) h

end EtaleHomotopy
