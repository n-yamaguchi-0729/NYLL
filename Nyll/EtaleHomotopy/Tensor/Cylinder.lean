/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Comparison
public import Nyll.EtaleHomotopy.Hypercover.Prism

/-!
# The endpoints of the étale cylinder

The two sections of the simplicial cylinder pick out individual copies
in each degree. They lift to every tensor hypercover by the inclusions of
those copies. The étale tensor isomorphism thus carries them to the two
levelwise inclusions into the cylinder of the étale topological type.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}}

/-- The inclusion at either endpoint of the simplicial interval. -/
def tensorSchemeEndpoint (X : SimplicialObject Scheme.{u}) (i : Fin 2) :
    X ⟶ tensorScheme X Δ[1] where
  app s := Copies.ι (X.obj s) (Prism.vertex s i)
  naturality s _ b :=
    (Copies.ι_map (X.map b) ((Δ[1] : SSet.{u}).map b) (Prism.vertex s i)).symm

@[reassoc (attr := simp)]
theorem tensorSchemeEndpoint_projection (X : SimplicialObject Scheme.{u}) (i : Fin 2) :
    tensorSchemeEndpoint X i ≫ tensorSchemeProjection X Δ[1] = 𝟙 X :=
  NatTrans.ext (funext fun s => Copies.ι_fold (Prism.vertex s i))

/-- The endpoint inclusion as a map of admissible bases. -/
def tensorBaseEndpoint (X : P.Base) (i : Fin 2) : X ⟶ tensorBase X Δ[1] :=
  ObjectProperty.homMk (tensorSchemeEndpoint X.obj i)

namespace HRR

/-- A lift of the endpoint inclusion to any rigid hypercover. -/
def tensorEndpoint {X : SimplicialObject Scheme.{u}} (U : HRR P X) (i : Fin 2) :
    U.OverHom (U.tensor Δ[1]) (tensorSchemeEndpoint X i) :=
  ⟨fun s => U.tensorInclusion (K := Δ[1]) (Prism.vertex s i)⟩

/-- The endpoint of the product at a stage picks the same copy as the
lift of the corresponding endpoint of the simplicial scheme. -/
@[reassoc]
theorem tensorStageIso_endpoint (X : P.Base) (U : HRR P X.obj) (i : Fin 2) :
    Prism.endMap ((diagram X).obj U) i ≫ (tensorStageIso X Δ[1] U).hom =
      stageMap (X := X) (Y := tensorBase X Δ[1]) (U.tensorEndpoint i) := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro x
  exact Copies.componentEquiv_apply x (Prism.vertex s i)

end HRR

/-- The levelwise endpoint inclusion for a pro-simplicial set. -/
def ProSSet.cylinderEndpoint (A : ProSSet.{u}) (i : Fin 2) :
    A ⟶ (times Δ[1]).obj A :=
  Pro.strict (𝟭 A.I) {
    app := fun j => Prism.endMap (A.diagram.obj j) i
    naturality := fun _ _ _ => rfl }

/-- The finite tensor formula identifies both endpoint maps. -/
@[reassoc]
theorem etaleSimplexIso_endpoint (X : P.Base) (i : Fin 2) :
    etaleTypeMap (tensorBaseEndpoint X i) ≫ (etaleSimplexIso X 1).hom =
      ProSSet.cylinderEndpoint (etaleType X) i := by
  refine Pro.hom_ext fun (U : HRR P X.obj) => ?_
  change (etaleType X).post (HRR.tensorStageIso X Δ[1] U).inv
      ((etaleTypeMap (tensorBaseEndpoint X i)).app (U.tensor Δ[1])) =
    (etaleType X).stage U (Prism.endMap ((HRR.diagram X).obj U) i)
  erw [etaleTypeMap_app_of_over (f := tensorBaseEndpoint X i) (U.tensorEndpoint i),
    Pro.post_stage, ← HRR.tensorStageIso_endpoint, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Restricting the inverse comparison to an endpoint gives the map
induced by the corresponding inclusion of simplicial schemes. -/
@[reassoc]
theorem etaleSimplexIso_inv_endpoint (X : P.Base) (i : Fin 2) :
    ProSSet.cylinderEndpoint (etaleType X) i ≫ (etaleSimplexIso X 1).inv =
      etaleTypeMap (tensorBaseEndpoint X i) := by
  rw [← etaleSimplexIso_endpoint, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end EtaleHomotopy
