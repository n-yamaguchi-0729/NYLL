/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.CechTarget
public import Nyll.EtaleHomotopy.Relative.GaloisIndex

/-!
# The diagram of Čech nerves of pointed Galois covers

Taking the Čech nerve defines a diagram of marked hypercovers with
special arrows on the pointed Galois index of a connected scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.PointedGaloisCover

variable {Y : Scheme.{u}} [ConnectedSpace Y] {y : GeometricPoint Y}

/-- The pointed Čech hypercover of a Galois object. -/
def nerve (A : PointedGaloisCover y) : SpecialHypercover y.hom :=
  SpecialHypercover.cech A.obj.hom (lift A) (lift_hom A)

variable {A B C : PointedGaloisCover y}

/-- A pointed map of Galois objects induces a special map. -/
def nerveMap (a : A ⟶ B) : nerve A ⟶ nerve B :=
  SpecialHypercover.cechMap A.obj.hom B.obj.hom (lift_hom A) (lift_hom B) a.val.left
    (MorphismProperty.Over.w a.val) (lift_map a)

private theorem square (a : A ⟶ B) : a.val.left ≫ B.obj.hom = A.obj.hom ≫ 𝟙 Y :=
  (MorphismProperty.Over.w a.val).trans (Category.comp_id _).symm

/-- The Čech nerve diagram on the index ET/Y. -/
def diagram (y : GeometricPoint Y) : PointedGaloisCover y ⥤ SpecialHypercover y.hom where
  obj := nerve
  map := nerveMap
  map_id A := by
    refine SpecialHypercover.Hom.ext (ULift.ext (EtaleDiagram.Hom.ext ?_))
    funext n hn
    exact EtaleDiagram.Cech.map_id A.obj.hom (𝟙 A.obj.left) (𝟙 Y) (square (𝟙 A)) rfl n
  map_comp {A B C} a b := by
    refine SpecialHypercover.Hom.ext (ULift.ext (EtaleDiagram.Hom.ext ?_))
    funext n hn
    exact EtaleDiagram.Cech.map_comp C.obj.hom B.obj.hom A.obj.hom b.val.left (𝟙 Y) (square b)
      a.val.left (𝟙 Y) (square a) (a.val.left ≫ b.val.left) (𝟙 Y) (square (a ≫ b)) rfl n

end EtaleHomotopy.PointedGaloisCover
