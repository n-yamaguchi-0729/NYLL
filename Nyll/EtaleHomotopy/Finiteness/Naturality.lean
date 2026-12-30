/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Map
public import Nyll.EtaleHomotopy.Fibration.PointedNaturality

/-!
# The two natural maps of Corollary 7.2

On the full subcategory of levelwise noetherian pointed simplicial
schemes, both the ordinary and rigid pointed types can be compared
with the noetherian one by a natural span.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedBase

variable (P : PointFamily.{u}) (i : P.ι)

/-- The full subcategory on levelwise noetherian pointed simplicial schemes. -/
def noetherian : ObjectProperty (PointedBase P i) :=
  fun X => NoetherianLevels X.right.obj

/-- The pointed pro-homotopy type of noetherian hypercovers as a functor. -/
def noetherianType : (noetherian P i).FullSubcategory ⥤
    Pro.{u + 1, u + 1} HoPointedSSet.{u} where
  obj X := PointedNHR.proType X.property X.obj.basePoint (P.pt i)
  map {X Y} f := PointedNHR.proTypeMap (P.pt i) X.property Y.property
    f.hom.right.hom (basePoint_map f.hom)
  map_id X := PointedNHR.proTypeMap_id (P.pt i) X.property X.obj.basePoint
  map_comp {X Y Z} f g := (PointedNHR.proTypeMap_comp (P.pt i)
    X.property Y.property Z.property (f := f.hom.right.hom) (g := g.hom.right.hom)
    (basePoint_map f.hom) (basePoint_map g.hom) (basePoint_map (f.hom ≫ g.hom))).symm

/-- The natural map from all pointed hypercovers to the noetherian type. -/
def noetherianComparison :
    (noetherian P i).ι ⋙ hypercoverType P i ⟶ noetherianType P i where
  app X := PointedNHR.comparison X.property X.obj.basePoint (P.pt i)
  naturality X Y f := (PointedNHR.comparison_naturality (P.pt i) X.property Y.property
    f.hom.right.hom (basePoint_map f.hom)).symm

/-- The other leg of the same natural span, with target the rigid étale type. -/
def rigidComparison :
    (noetherian P i).ι ⋙ hypercoverType P i ⟶
      (noetherian P i).ι ⋙ pointedEtaleTopologicalType P i ⋙ toProHoPointedSSet :=
  Functor.whiskerLeft (noetherian P i).ι (comparisonNatTrans P i)

end EtaleHomotopy.PointedBase
