/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Comparison

/-!
# Naturality of the étale tensor formula

At a target hypercover, tensor the rigid pullback along the map of bases
with the map of labels. This computes the component of the pro-morphism
even if the tensor is not itself the chosen rigid pullback. The forward
comparison is therefore natural without a finiteness hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y : P.Base} {K L : SSet.{u}}

/-- Functoriality in the simplicial set of labels of a levelwise product. -/
def ProSSet.timesFunctor : SSet.{u} ⥤ ProSSet.{u} ⥤ ProSSet.{u} :=
  tensoringRight SSet ⋙ Pro.mapFunctor SSet SSet

namespace HRR

/-- The stage comparison, oriented from the tensor hypercover to the product. -/
@[reassoc]
theorem tensorStageIso_inv_naturality {U : HRR P X.obj} {V : HRR P Y.obj}
    {f : X.obj ⟶ Y.obj} (φ : U.OverHom V f) (g : K ⟶ L) :
    stageMap (X := tensorBase X K) (Y := tensorBase Y L) (tensorOverHom φ g) ≫
        (tensorStageIso Y L V).inv =
      (tensorStageIso X K U).inv ≫ (stageMap (X := X) (Y := Y) φ ⊗ₘ g) := by
  apply (cancel_mono (tensorStageIso Y L V).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    tensorStageIso_naturality, Iso.inv_hom_id_assoc]

end HRR

/-- Naturality of the comparison on pro-objects in both the simplicial
scheme and the simplicial set. -/
@[reassoc]
theorem etaleTensorComparison_naturality (f : X ⟶ Y) (g : K ⟶ L) :
    etaleTypeMap (tensorBaseMap f g) ≫ (etaleTensorComparison Y L).toHom =
      (etaleTensorComparison X K).toHom ≫ (ProSSet.times K).map (etaleTypeMap f) ≫
        (ProSSet.timesFunctor.map g).app (etaleType Y) := by
  refine Pro.hom_ext fun (V : HRR P Y.obj) => ?_
  let U := HRR.pull f.hom V
  let φ := HRR.pullMap f.hom V
  change (etaleType (tensorBase X K)).post (HRR.tensorStageIso Y L V).inv
      ((etaleTypeMap (tensorBaseMap f g)).app (V.tensor L)) =
    (etaleType (tensorBase X K)).stage (U.tensor K) ((HRR.tensorStageIso X K U).inv ≫
      (HRR.stageMap (X := X) (Y := Y) φ ▷ K) ≫ ((HRR.diagram Y).obj V ◁ g))
  erw [etaleTypeMap_app_of_over (f := tensorBaseMap f g) (HRR.tensorOverHom φ g),
    Pro.post_stage, ← tensorHom_def, HRR.tensorStageIso_inv_naturality]
  rfl

/-- The finite tensor formula is a natural isomorphism of functors of the base. -/
def etaleTensorNatIso (P : PointFamily.{u}) (K : SSet.{u}) [K.Finite] :
    tensorFunctor P K ⋙ etaleTopologicalType P ≅ etaleTopologicalType P ⋙ ProSSet.times K :=
  NatIso.ofComponents (fun X => etaleTensorIso X K) fun {X Y} f => by
    have h := etaleTensorComparison_naturality f (𝟙 K)
    erw [ProSSet.timesFunctor.map_id, NatTrans.id_app, Category.comp_id] at h
    exact h

/-- The inverse comparison commutes with simultaneous maps of finite
label sets and arbitrary maps of admissible bases. -/
@[reassoc]
theorem etaleTensorIso_inv_naturality [K.Finite] [L.Finite] (f : X ⟶ Y) (g : K ⟶ L) :
    (etaleTensorIso X K).inv ≫ etaleTypeMap (tensorBaseMap f g) =
      (ProSSet.times K).map (etaleTypeMap f) ≫
        (ProSSet.timesFunctor.map g).app (etaleType Y) ≫ (etaleTensorIso Y L).inv := by
  apply (cancel_mono (etaleTensorIso Y L).hom).mp
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    etaleTensorIso_hom, etaleTensorComparison_naturality, ← etaleTensorIso_hom,
    Iso.inv_hom_id_assoc]
  rfl

end EtaleHomotopy
