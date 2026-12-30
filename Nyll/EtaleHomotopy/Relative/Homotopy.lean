/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Category

/-!
# Homotopies of relative hypercovers

A homotopy of pairs is a pair of compatible simplicial homotopies
fixing the two marked points. It is stable under composition on either
side, so its equivalence closure already defines a category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace SpecialHypercover

variable {U V W : SpecialHypercover x}

/-- The degenerate simplex on the distinguished vertex. -/
def markedSimplex (U : SpecialHypercover x) (n : ℕ) : T ⟶ U.cover.obj n trivial :=
  U.lift ≫ U.cover.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) trivial trivial

@[reassoc]
theorem map_markedSimplex (a : U ⟶ V) (n : ℕ) :
    U.markedSimplex n ≫ a.map.down.app n trivial = V.markedSimplex n := by
  rw [markedSimplex, Category.assoc, a.map.down.naturality, ← Category.assoc, a.w]
  rfl

/-- A simplicial homotopy constant at the marked vertex. -/
structure Homotopy (a b : U ⟶ V) where
  /-- The homotopy of underlying augmented diagrams. -/
  hom : EtaleDiagram.Homotopy a.map.down b.map.down
  /-- The restriction to the marked point is constant. -/
  marked (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    U.markedSimplex n ≫ hom.app n d = V.markedSimplex n

variable {a b : U ⟶ V} (H : Homotopy a b)

/-- Precomposition of a homotopy preserving the marked point. -/
def Homotopy.precomp (i : W ⟶ U) : Homotopy (i ≫ a) (i ≫ b) where
  hom := (H.hom.precomp i.map.down).changeBase (Category.id_comp _)
  marked n d := by
    change W.markedSimplex n ≫ i.map.down.app n trivial ≫ H.hom.app n d = _
    rw [map_markedSimplex_assoc, H.marked]

/-- Postcomposition of a homotopy preserving the marked point. -/
def Homotopy.postcomp (j : V ⟶ W) : Homotopy (a ≫ j) (b ≫ j) where
  hom := (H.hom.postcomp j.map.down).changeBase (Category.id_comp _)
  marked n d := by
    change U.markedSimplex n ≫ H.hom.app n d ≫ j.map.down.app n trivial = _
    rw [← Category.assoc, H.marked, map_markedSimplex]

/-- One elementary homotopy between special maps. -/
def homotopyRel (x : T ⟶ X) : HomRel (SpecialHypercover x) :=
  fun _ _ a b => Nonempty (Homotopy a b)

instance (x : T ⟶ X) : HomRel.IsStableUnderPrecomp (homotopyRel x) where
  comp_left {_ _ _} i {_ _} h := h.elim fun K => ⟨K.precomp i⟩

instance (x : T ⟶ X) : HomRel.IsStableUnderPostcomp (homotopyRel x) where
  comp_right j h := h.elim fun K => ⟨K.postcomp j⟩

end SpecialHypercover

namespace RelativeHypercover

variable {U V W : RelativeHypercover x f}

/-- A categorical homotopy of pairs. -/
structure Homotopy (a b : U ⟶ V) where
  /-- The homotopy on the source. -/
  source : SpecialHypercover.Homotopy a.source b.source
  /-- The homotopy on the target. -/
  target : SpecialHypercover.Homotopy a.target b.target
  /-- The homotopies commute with the relative structure maps at every interval simplex. -/
  w (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) : source.hom.app n d ≫ V.map.app n trivial =
    U.map.app n trivial ≫ target.hom.app n d

variable {a b : U ⟶ V} (H : Homotopy a b)

/-- Precomposition of a homotopy of pairs. -/
def Homotopy.precomp (i : W ⟶ U) : Homotopy (i ≫ a) (i ≫ b) where
  source := H.source.precomp i.source
  target := H.target.precomp i.target
  w n d := by
    change (i.source.map.down.app n trivial ≫ H.source.hom.app n d) ≫ V.map.app n trivial =
      W.map.app n trivial ≫ i.target.map.down.app n trivial ≫ H.target.hom.app n d
    rw [Category.assoc, H.w, ← Category.assoc, i.square.w, Category.assoc]

/-- Postcomposition of a homotopy of pairs. -/
def Homotopy.postcomp (j : V ⟶ W) : Homotopy (a ≫ j) (b ≫ j) where
  source := H.source.postcomp j.source
  target := H.target.postcomp j.target
  w n d := by
    change (H.source.hom.app n d ≫ j.source.map.down.app n trivial) ≫ W.map.app n trivial =
      U.map.app n trivial ≫ H.target.hom.app n d ≫ j.target.map.down.app n trivial
    rw [Category.assoc, j.square.w, ← Category.assoc, H.w, Category.assoc]

/-- One elementary homotopy of pairs. -/
def homotopyRel (x : T ⟶ X) (f : X ⟶ Y) : HomRel (RelativeHypercover x f) :=
  fun _ _ a b => Nonempty (Homotopy a b)

instance (x : T ⟶ X) (f : X ⟶ Y) : HomRel.IsStableUnderPrecomp (homotopyRel x f) where
  comp_left {_ _ _} i {_ _} h := h.elim fun K => ⟨K.precomp i⟩

instance (x : T ⟶ X) (f : X ⟶ Y) : HomRel.IsStableUnderPostcomp (homotopyRel x f) where
  comp_right j h := h.elim fun K => ⟨K.postcomp j⟩

end RelativeHypercover

end EtaleHomotopy
