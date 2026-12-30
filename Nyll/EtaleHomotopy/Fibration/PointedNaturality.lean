/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedTypeFunctor
public import Nyll.EtaleHomotopy.Fibration.PointedComparison

/-!
# Natural comparison from the pointed hypercover type to the rigid type

Both comparisons over a morphism of pointed simplicial schemes can be
evaluated on the rigid pullback of a target hypercover. The underlying
map of pointed hypercovers represents the ordinary pro-map at that
stage and gives the same map of pointed simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedBase

variable {P : PointFamily.{u}} {i : P.ι} {X Y : PointedBase P i}

/-- The equation on marked vertices in the underlying simplicial schemes. -/
theorem basePoint_map (f : X ⟶ Y) :
    X.basePoint ≫ f.right.hom.app (op ⦋0⦌) = Y.basePoint := StructuredArrow.w f

/-- A rigid map over a pointed map gives a pointed map of ordinary hypercovers. -/
def forgetRigidMap (f : X ⟶ Y) {U : HRR P X.right.obj} {V : HRR P Y.right.obj}
    (φ : U.OverHom V f.right.hom) :
    PointedHypercover.MapOver f.right.hom (X.pointedCover U) (Y.pointedCover V) where
  map := φ.toHypercover (PointFamily.covers_levels X.right) (PointFamily.covers_levels Y.right)
  over := ((φ.app (op ⦋0⦌)).vertex_app trivial X.hom).trans
    (congrArg ((V.row (op ⦋0⦌)).vertex trivial) (basePoint_map f))

/-- The pointed pro-homotopy type from ordinary pointed hypercovers. -/
def hypercoverType (P : PointFamily.{u}) (i : P.ι) :
    PointedBase P i ⥤ Pro.{u + 1, u + 1} HoPointedSSet.{u} where
  obj X := PointedHR.proType X.basePoint (P.pt i)
  map f := PointedHR.proTypeMap (P.pt i) f.right.hom (basePoint_map f)
  map_id X := PointedHR.proTypeMap_id (P.pt i) X.basePoint
  map_comp f g := (PointedHR.proTypeMap_comp (P.pt i) (f := f.right.hom) (g := g.right.hom)
    (basePoint_map f) (basePoint_map g) (basePoint_map (f ≫ g))).symm

/-- The comparison from ordinary pointed hypercovers to rigid ones is natural. -/
@[reassoc]
theorem comparison_naturality (f : X ⟶ Y) :
    X.comparison ≫ toProHoPointedSSet.map (etaleTypeMap f) =
      PointedHR.proTypeMap (P.pt i) f.right.hom (basePoint_map f) ≫ Y.comparison := by
  apply Pro.Hom.ext
  intro V
  let U := HRR.pull f.right.hom V
  let p := forgetRigidMap f (HRR.pullMap f.right.hom V)
  refine Eq.trans ?_ ((PointedHR.proType Y.basePoint (P.pt i)).comp_reindexHom_app
    Y.toPointedHR (PointedHR.proTypeMap (P.pt i) f.right.hom (basePoint_map f)) V).symm
  refine Eq.trans ?_ (PointedHR.proTypeMap_app (P.pt i) (basePoint_map f) (f := f.right.hom)
    (U := X.toPointedHR.obj U) (V := Y.toPointedHR.obj V) p).symm
  exact congrArg ((PointedHR.proType X.basePoint (P.pt i)).stage (X.toPointedHR.obj U))
    (Category.id_comp (pointedHomotopyType.map (p.stage (P.pt i))))

/-- The natural arrow from the pointed hypercover type to the rigid étale type. -/
def comparisonNatTrans (P : PointFamily.{u}) (i : P.ι) :
    hypercoverType P i ⟶ pointedEtaleTopologicalType P i ⋙ toProHoPointedSSet where
  app X := X.comparison
  naturality _ _ f := (comparison_naturality f).symm

end EtaleHomotopy.PointedBase
