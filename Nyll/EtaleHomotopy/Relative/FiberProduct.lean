/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.BaseChange
public import Nyll.EtaleHomotopy.Relative.Cube

/-!
# Common refinements in the relative category

Products over a common target have special projections on each side
and special corner maps. The pullback object is used as a common
refinement. No universal property in the category restricted to
special maps is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace SpecialHypercover

variable {U V W : SpecialHypercover x} (a : U ⟶ W) (b : V ⟶ W)

/-- The underlying fiber product, marked by the common lift. -/
def fiberProduct : SpecialHypercover x where
  cover := Hypercover.fiberProduct (U := U.cover) (V := V.cover) (W := W.cover)
    a.map.down b.map.down b.special
  lift := pullback.lift U.lift V.lift (a.w.trans b.w.symm)
  over := by
    change pullback.lift U.lift V.lift (a.w.trans b.w.symm) ≫
      pullback.fst (a.map.down.app 0 trivial) (b.map.down.app 0 trivial) ≫ U.cover.π 0 trivial = x
    rw [pullback.lift_fst_assoc, U.over]

/-- First projection of the common refinement. -/
def fst : fiberProduct a b ⟶ U :=
  ⟨⟨EtaleDiagram.fiberFst a.map.down b.map.down⟩, EtaleDiagram.isSpecial_fiberFst _ _ b.special,
    pullback.lift_fst _ _ _⟩

/-- Second projection of the common refinement. -/
def snd : fiberProduct a b ⟶ V :=
  ⟨⟨EtaleDiagram.fiberSnd a.map.down b.map.down⟩,
    a.special.of_isPullback fun n hn =>
      (EtaleDiagram.isPullback_fiber a.map.down b.map.down n hn).flip,
    pullback.lift_snd _ _ _⟩

/-- Each degree is a scheme-theoretic pullback. -/
theorem isPullback_fiber (n : ℕ) (hn : allDegrees n) :
    IsPullback ((fst a b).map.down.app n hn) ((snd a b).map.down.app n hn)
      (a.map.down.app n hn) (b.map.down.app n hn) :=
  EtaleDiagram.isPullback_fiber a.map.down b.map.down n hn

theorem condition : fst a b ≫ a = snd a b ≫ b :=
  Hom.ext (ULift.ext (EtaleDiagram.Hom.ext (funext fun n => funext fun hn =>
    (isPullback_fiber a b n hn).w)))

end SpecialHypercover

namespace RelativeHypercover

open SpecialHypercover

variable {U V W : RelativeHypercover x f} (a : U ⟶ W) (b : V ⟶ W)

/-- The structure morphism on the fiber products of source and target. -/
def fiberMap :
    (SpecialHypercover.fiberProduct a.source b.source).cover.Hom
      (SpecialHypercover.fiberProduct a.target b.target).cover f :=
  EtaleDiagram.fiberLift a.target.map.down b.target.map.down
    ((fst a.source b.source).map.down.comp U.map |>.changeBase (Category.id_comp _))
    ((snd a.source b.source).map.down.comp V.map |>.changeBase (Category.id_comp _)) (by
      intro n hn
      change ((fst a.source b.source).map.down.app n hn ≫ U.map.app n hn) ≫
          a.target.map.down.app n hn =
        ((snd a.source b.source).map.down.app n hn ≫ V.map.app n hn) ≫ b.target.map.down.app n hn
      rw [Category.assoc, Category.assoc, ← a.square.w, ← b.square.w, ← Category.assoc,
        ← Category.assoc, (isPullback_fiber a.source b.source n hn).w])

/-- The first projection commutes with the structure morphism. -/
@[reassoc]
theorem fst_fiberMap (n : ℕ) (hn : allDegrees n) :
    (fst a.source b.source).map.down.app n hn ≫ U.map.app n hn =
      (fiberMap a b).app n hn ≫ (fst a.target b.target).map.down.app n hn :=
  by
    unfold fiberMap
    erw [EtaleDiagram.fiberLift_fst]
    rfl

/-- The second projection commutes with the structure morphism. -/
@[reassoc]
theorem snd_fiberMap (n : ℕ) (hn : allDegrees n) :
    (snd a.source b.source).map.down.app n hn ≫ V.map.app n hn =
      (fiberMap a b).app n hn ≫ (snd a.target b.target).map.down.app n hn :=
  by
    unfold fiberMap
    erw [EtaleDiagram.fiberLift_snd]
    rfl

/-- The first corner map is special by the pullback sublemma. -/
theorem specialSquare_fst :
    EtaleDiagram.IsSpecialSquare (fst a.source b.source).map.down (fst a.target b.target).map.down
      (fiberMap a b) U.map :=
  b.square.pullback (isPullback_fiber a.source b.source) (isPullback_fiber a.target b.target)
    a.square.w (fst_fiberMap a b) (snd_fiberMap a b)

/-- The second corner map is special by the same sublemma on the flipped cube. -/
theorem specialSquare_snd :
    EtaleDiagram.IsSpecialSquare (snd a.source b.source).map.down (snd a.target b.target).map.down
      (fiberMap a b) V.map :=
  a.square.pullback (fun n hn => (isPullback_fiber a.source b.source n hn).flip)
    (fun n hn => (isPullback_fiber a.target b.target n hn).flip)
    b.square.w (snd_fiberMap a b) (fst_fiberMap a b)

/-- A relative hypercover whose two sides are the indicated fiber products. -/
def fiberProduct : RelativeHypercover x f where
  source := SpecialHypercover.fiberProduct a.source b.source
  target := SpecialHypercover.fiberProduct a.target b.target
  map := fiberMap a b
  special := (specialSquare_fst a b).left U.special
  w := by
    apply (isPullback_fiber a.target b.target 0 trivial).hom_ext
    · rw [Category.assoc, ← fst_fiberMap, ← Category.assoc, (fst a.source b.source).w,
        U.w, (fst a.target b.target).w]
    · rw [Category.assoc, ← snd_fiberMap, ← Category.assoc, (snd a.source b.source).w,
        V.w, (snd a.target b.target).w]

/-- The morphism to the first relative hypercover. -/
def fiberFst : fiberProduct a b ⟶ U :=
  ⟨fst a.source b.source, fst a.target b.target, specialSquare_fst a b⟩

/-- The morphism to the second relative hypercover. -/
def fiberSnd : fiberProduct a b ⟶ V :=
  ⟨snd a.source b.source, snd a.target b.target, specialSquare_snd a b⟩

/-- The common refinement completes the cospan to a commutative square. -/
theorem fiberCondition : fiberFst a b ≫ a = fiberSnd a b ≫ b :=
  Hom.ext (condition a.source b.source) (condition a.target b.target)

end RelativeHypercover

end EtaleHomotopy
