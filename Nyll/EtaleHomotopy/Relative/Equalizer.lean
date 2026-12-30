/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.EqualizerMap
public import Nyll.EtaleHomotopy.Relative.Codirected

/-!
# Cofilteredness of the relative homotopy category

Friedlander, *Fibrations in étale homotopy theory*, Proposition 1.4.
The two marked homotopy equalizers form a relative hypercover and
give an explicit compatible pair of homotopies after refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace SpecialHypercover

variable {U V : SpecialHypercover x} (a b : U ⟶ V)

/-- The first component of the homotopy equalizer preserves the marked lift. -/
theorem equalizerMap_lift :
    (homotopyEqualizer a b).lift ≫
      (Hypercover.equalizerMap a.map.down b.map.down).app 0 trivial = U.lift :=
  (equalizerMap a b).w

end SpecialHypercover

namespace RelativeHypercover

variable {U V : RelativeHypercover x f} (a b : U ⟶ V)

private theorem lift_condition {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : C ⟶ D} {l : A ⟶ C} {r : B ⟶ D}
    {u : T ⟶ A} {v : T ⟶ B} {w : T ⟶ C} {z : T ⟶ D}
    (he : a ≫ r = l ≫ b) (hu : u ≫ l = w) (hv : v ≫ r = z) (hw : w ≫ b = z) :
    (u ≫ a) ≫ r = v ≫ r := by
  rw [Category.assoc, he, ← Category.assoc, hu, hv, hw]

/-- Naturality of the distinguished lifts on the homotopy equalizers. -/
theorem equalizerStructure_lift :
    (SpecialHypercover.homotopyEqualizer a.source b.source).lift ≫
        (equalizerStructure a b).app 0 trivial =
      (SpecialHypercover.homotopyEqualizer a.target b.target).lift := by
  apply (EtaleDiagram.isPullback_fiber
    (Hypercover.pair V.target.cover V.target.cover a.target.map.down b.target.map.down)
    V.target.cover.pathEndpoints 0 trivial).hom_ext
  · exact lift_condition (equalizerStructure_fst a b 0)
      (SpecialHypercover.equalizerMap_lift a.source b.source)
      (SpecialHypercover.equalizerMap_lift a.target b.target) U.w
  · exact lift_condition (equalizerStructure_snd a b 0)
      (SpecialHypercover.equalizerPath_lift a.source b.source)
      (SpecialHypercover.equalizerPath_lift a.target b.target)
      (V.source.constantPath_map V.target V.map V.w)

/-- The relative hypercover of paths between the images under two parallel maps. -/
def homotopyEqualizer : RelativeHypercover x f where
  source := SpecialHypercover.homotopyEqualizer a.source b.source
  target := SpecialHypercover.homotopyEqualizer a.target b.target
  map := equalizerStructure a b
  special := (specialSquare_equalizer a b).left U.special
  w := equalizerStructure_lift a b

/-- The equalizing refinement is a genuine morphism of relative hypercovers. -/
def equalizerMap : homotopyEqualizer a b ⟶ U :=
  ⟨SpecialHypercover.equalizerMap a.source b.source,
    SpecialHypercover.equalizerMap a.target b.target, specialSquare_equalizer a b⟩

private theorem eval_condition {A B C D E F : Scheme.{u}}
    {a : A ⟶ B} {b : B ⟶ C} {c : D ⟶ E} {d : E ⟶ F}
    {p : A ⟶ D} {q : B ⟶ E} {r : C ⟶ F}
    (ha : p ≫ c = a ≫ q) (hb : q ≫ d = b ≫ r) :
    (a ≫ b) ≫ r = p ≫ c ≫ d := by
  rw [Category.assoc, ← hb, ← Category.assoc, ← ha, Category.assoc]

/-- The path evaluations agree over every simplex of the interval. -/
theorem equalizerHomotopy_w (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    (SpecialHypercover.equalizerHomotopy a.source b.source).hom.app n d ≫
      V.map.app n trivial =
    (equalizerStructure a b).app n trivial ≫
      (SpecialHypercover.equalizerHomotopy a.target b.target).hom.app n d :=
  eval_condition (equalizerStructure_snd a b n) (V.map.pathMap_eval n d)

/-- The two path homotopies form a homotopy of pairs. -/
def equalizerHomotopy : Homotopy (equalizerMap a b ≫ a) (equalizerMap a b ≫ b) where
  source := SpecialHypercover.equalizerHomotopy a.source b.source
  target := SpecialHypercover.equalizerHomotopy a.target b.target
  w := equalizerHomotopy_w a b

end RelativeHypercover

namespace RelativeHR

open RelativeHypercover

/-- The relative homotopy category is cofiltered. -/
instance (x : T ⟶ X) (f : X ⟶ Y) : IsCofiltered (RelativeHR x f) where
  nonempty := ⟨(quotient x f).obj (const x f)⟩
  cone_objs U V := ⟨(quotient x f).obj (fiberProduct U.as.toBase V.as.toBase),
    (quotient x f).map (fiberFst U.as.toBase V.as.toBase),
    (quotient x f).map (fiberSnd U.as.toBase V.as.toBase), trivial⟩
  cone_maps U V a b := by
    obtain ⟨r, rfl⟩ := exists_map a
    obtain ⟨s, rfl⟩ := exists_map b
    refine ⟨(quotient x f).obj (homotopyEqualizer r s),
      (quotient x f).map (equalizerMap r s), ?_⟩
    rw [← (quotient x f).map_comp, ← (quotient x f).map_comp]
    exact CategoryTheory.Quotient.sound _ ⟨equalizerHomotopy r s⟩

end RelativeHR

end EtaleHomotopy
