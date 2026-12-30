/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Fibered
public import Nyll.EtaleHomotopy.Relative.StationaryEqualizer

/-!
# Relative hypercovers with target in a specified diagram

The category of Friedlander (1973), Corollary 1.5, uses the diagram of
Čech nerves of pointed Galois coverings. Here we allow an arbitrary
indexing category and a diagram of special hypercovers. Morphisms
are commuting squares over arrows of the index with special corner map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I]

/-- A relative hypercover whose target is prescribed by its index. -/
structure RelativeSystem (D : I ⥤ SpecialHypercover (x ≫ f)) where
  /-- The chosen index in the target diagram. -/
  index : I
  /-- A marked source over the given scheme. -/
  source : SpecialHypercover x
  /-- The structure map to the prescribed target. -/
  map : source.cover.Hom (D.obj index).cover f
  /-- The structure map is special. -/
  special : map.IsSpecial
  /-- The marking is preserved. -/
  w : source.lift ≫ map.app 0 trivial = (D.obj index).lift

namespace RelativeSystem

variable {D : I ⥤ SpecialHypercover (x ≫ f)}

/-- The underlying relative hypercover. -/
def relative (U : RelativeSystem D) : RelativeHypercover x f :=
  ⟨U.source, D.obj U.index, U.map, U.special, U.w⟩

/-- A refinement lying over an arrow in the prescribed diagram. -/
@[ext]
structure Hom (U V : RelativeSystem D) where
  /-- The map of indices. -/
  index : U.index ⟶ V.index
  /-- The map on sources. -/
  source : U.source ⟶ V.source
  /-- The special commuting square over the given index arrow. -/
  square : EtaleDiagram.IsSpecialSquare source.map.down (D.map index).map.down U.map V.map

instance : Category (RelativeSystem D) where
  Hom := Hom
  id U := ⟨𝟙 _, 𝟙 _, by
    rw [D.map_id]
    exact EtaleDiagram.IsSpecialSquare.id U.map⟩
  comp a b := ⟨a.index ≫ b.index, a.source ≫ b.source, by
    rw [D.map_comp]
    exact a.square.comp b.square⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable {U V W : RelativeSystem D}

/-- A map in this category determines an ordinary relative square. -/
def relativeMap (a : U ⟶ V) : U.relative ⟶ V.relative :=
  ⟨a.source, D.map a.index, a.square⟩

variable (D)

/-- Projection to the prescribed target index. -/
def projection : RelativeSystem D ⥤ I where
  obj U := U.index
  map a := a.index

/-- Forget the target index and keep its pointed hypercover. -/
def forget : RelativeSystem D ⥤ RelativeHypercover x f where
  obj U := U.relative
  map a := relativeMap a
  map_id _ := RelativeHypercover.Hom.ext rfl (D.map_id _)
  map_comp _ _ := RelativeHypercover.Hom.ext rfl (D.map_comp _ _)

/-- The canonical object over an index, with source given by base change. -/
def ofIndex (i : I) : RelativeSystem D where
  index := i
  source := (RelativeHypercover.ofTarget x f (D.obj i)).source
  map := (RelativeHypercover.ofTarget x f (D.obj i)).map
  special := (RelativeHypercover.ofTarget x f (D.obj i)).special
  w := (RelativeHypercover.ofTarget x f (D.obj i)).w

variable {D}

/-- Refine the source while leaving the prescribed index unchanged. -/
def refineSource (U : RelativeSystem D) {Z : SpecialHypercover x} (a : Z ⟶ U.source) :
    RelativeSystem D where
  index := U.index
  source := Z
  map := (U.relative.refineSource a).map
  special := (U.relative.refineSource a).special
  w := (U.relative.refineSource a).w

/-- Projection from a refinement over the same target. -/
def sourceMap (U : RelativeSystem D) {Z : SpecialHypercover x} (a : Z ⟶ U.source) :
    U.refineSource a ⟶ U :=
  ⟨𝟙 U.index, a, by
    erw [D.map_id]
    exact (U.relative.sourceMap a).square⟩

/-- For a square over an isomorphism of indices a special source map suffices. -/
def overIso (i : U.index ⟶ V.index) [IsIso i] (a : U.source ⟶ V.source)
    (h : ∀ n, a.map.down.app n trivial ≫ V.map.app n trivial =
      U.map.app n trivial ≫ (D.map i).map.down.app n trivial) : U ⟶ V := by
  refine ⟨i, a, fun n _ => h n, ?_⟩
  intro P j n hn s t z ht _ he
  obtain ⟨r, hr, ha⟩ := a.special.exists_lift s t ht
  refine ⟨r, hr, ha, ?_⟩
  have e := congrArg (r ≫ ·) (h n)
  rw [← Category.assoc, ha, ← Category.assoc, he] at e
  have w : (D.map i).map.down.app n trivial ≫ (D.map (inv i)).map.down.app n trivial = 𝟙 _ :=
    congrArg (fun k : D.obj U.index ⟶ D.obj U.index => k.map.down.app n trivial)
      ((D.map_comp i (inv i)).symm.trans ((congrArg D.map (IsIso.hom_inv_id i)).trans
        (D.map_id U.index)))
  have eq := congrArg (· ≫ (D.map (inv i)).map.down.app n trivial) e
  rw [Category.assoc, Category.assoc, w, Category.comp_id, Category.comp_id] at eq
  exact eq.symm

end RelativeSystem

end EtaleHomotopy
