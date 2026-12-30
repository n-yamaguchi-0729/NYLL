/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Square
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory

/-!
# Relative étale hypercovers

Friedlander, *Fibrations in étale homotopy theory*, Definition 1.1.
A test scheme marks the vertex. Taking a geometric point gives the
pointed category, and taking the empty scheme imposes no marking.
In both cases arrows are required to be special.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}}

/-- An ordinary hypercover with a chosen lift. Its category only uses
special morphisms, as in the 1973 paper. -/
structure SpecialHypercover (x : T ⟶ X) where
  /-- The underlying hypercover. -/
  cover : Hypercover X
  /-- A marked vertex. -/
  lift : T ⟶ cover.obj 0 trivial
  /-- The marking lies over the prescribed point. -/
  over : lift ≫ cover.π 0 trivial = x

namespace SpecialHypercover

variable {x : T ⟶ X}

/-- Special morphisms preserving the marked vertex. -/
@[ext]
structure Hom (U V : SpecialHypercover x) where
  /-- The morphism of ordinary hypercovers. -/
  map : U.cover ⟶ V.cover
  /-- The morphism is special. -/
  special : map.down.IsSpecial
  /-- The morphism preserves the lift. -/
  w : U.lift ≫ map.down.app 0 trivial = V.lift

instance (x : T ⟶ X) : SmallCategory (SpecialHypercover x) where
  Hom := Hom
  id U := ⟨𝟙 U.cover, EtaleDiagram.isSpecial_id _, Category.comp_id _⟩
  comp {U V W} φ ψ := ⟨φ.map ≫ ψ.map, (φ.special.comp ψ.special).changeBase (Category.id_comp _), by
    change U.lift ≫ φ.map.down.app 0 trivial ≫ ψ.map.down.app 0 trivial = W.lift
    rw [← Category.assoc, φ.w, ψ.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The constant marked hypercover. -/
def const (x : T ⟶ X) : SpecialHypercover x :=
  ⟨Hypercover.const X, x, Category.comp_id x⟩

/-- The augmentation to the constant hypercover. -/
def toBase (U : SpecialHypercover x) : U ⟶ const x :=
  ⟨⟨U.cover.toBase⟩, U.cover.isSpecial_toBase, U.over⟩

/-- Forget the specified lift and allow general morphisms. -/
def forget (x : T ⟶ X) : SpecialHypercover x ⥤ Hypercover X where
  obj U := U.cover
  map a := a.map

end SpecialHypercover

/-- A relative hypercover of a morphism, with compatible lifts of the base points.
Specialness over `f` means that the induced map to the base-changed target
lifts simplices with any prescribed boundary. -/
structure RelativeHypercover (x : T ⟶ X) (f : X ⟶ Y) where
  /-- The source hypercover. -/
  source : SpecialHypercover x
  /-- The target hypercover. -/
  target : SpecialHypercover (x ≫ f)
  /-- The morphism lying over the map of schemes. -/
  map : source.cover.Hom target.cover f
  /-- Lifting for the morphism to the target. -/
  special : map.IsSpecial
  /-- Compatibility of the markings. -/
  w : source.lift ≫ map.app 0 trivial = target.lift

namespace RelativeHypercover

variable {x : T ⟶ X} {f : X ⟶ Y}

/-- A pair of special maps whose induced map to the pullback is also special. -/
@[ext]
structure Hom (U V : RelativeHypercover x f) where
  /-- The map upstairs. -/
  source : U.source ⟶ V.source
  /-- The map downstairs. -/
  target : U.target ⟶ V.target
  /-- Commutativity and lifting for the induced morphism to the pullback. -/
  square : EtaleDiagram.IsSpecialSquare source.map.down target.map.down U.map V.map

instance (x : T ⟶ X) (f : X ⟶ Y) : SmallCategory (RelativeHypercover x f) where
  Hom := Hom
  id U := ⟨𝟙 _, 𝟙 _, EtaleDiagram.IsSpecialSquare.id U.map⟩
  comp φ ψ := ⟨φ.source ≫ ψ.source, φ.target ≫ ψ.target, φ.square.comp ψ.square⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Source projection from the category of relative hypercovers. -/
def sourceFunctor (x : T ⟶ X) (f : X ⟶ Y) : RelativeHypercover x f ⥤ SpecialHypercover x where
  obj U := U.source
  map a := a.source

/-- Target projection from the category of relative hypercovers. -/
def targetFunctor (x : T ⟶ X) (f : X ⟶ Y) :
    RelativeHypercover x f ⥤ SpecialHypercover (x ≫ f) where
  obj U := U.target
  map a := a.target

/-- A relative morphism induces a special map to the specified pullback. -/
theorem Hom.isSpecial_corner {U V : RelativeHypercover x f} (a : U ⟶ V) :
    (EtaleDiagram.fiberLift V.map a.target.map.down a.source.map.down U.map a.square.w).IsSpecial :=
  (EtaleDiagram.IsSpecialSquare.iff_isSpecial a.square.w).mp a.square

end RelativeHypercover

end EtaleHomotopy
