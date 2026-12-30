/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.HomotopyCategory
public import Nyll.EtaleHomotopy.Relative.FiberProduct
public import Nyll.EtaleHomotopy.Hypercover.HomotopyEqualizer
public import Nyll.EtaleHomotopy.Hypercover.PathFunctor
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Special refinements equalizing marked maps up to homotopy

The marking on a homotopy equalizer is obtained from the constant path
on the image of the distinguished vertex. This path is natural in maps
over arbitrary morphisms of the bases.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace SpecialHypercover

variable (U : SpecialHypercover x)

/-- The distinguished simplex as a section over the chosen test scheme. -/
def vertex : U.cover.sections x _⦋0⦌ := ⟨U.lift, U.over⟩

/-- The constant path on the marked section. -/
def constantPath : T ⟶ U.cover.path.obj 0 trivial :=
  U.cover.pathLift x (n := 0) (SSet.const U.vertex)

theorem constantPath_endpoint (e : Fin 2) :
    U.constantPath ≫ (U.cover.endpoint e).app 0 trivial = U.lift :=
  U.cover.pathLift_endpoint x (SSet.const U.vertex) e U.vertex (by
    rw [SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _)

theorem constantPath_eval (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    U.constantPath ≫ U.cover.path.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) trivial trivial ≫
      U.cover.pathEval n d = U.markedSimplex n :=
  U.cover.pathLift_eval x (SSet.const U.vertex) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) d

/-- A pointed map over the given base morphism preserves the constant path. -/
theorem constantPath_map (V : SpecialHypercover (x ≫ f)) (p : U.cover.Hom V.cover f)
    (hp : U.lift ≫ p.app 0 trivial = V.lift) :
    U.constantPath ≫ p.pathMap.app 0 trivial = V.constantPath := by
  apply V.cover.path_ext
  · rw [Category.assoc, p.pathMap.w, constantPath, constantPath,
      EtaleDiagram.pathLift_π_assoc, EtaleDiagram.pathLift_π]
  intro n a d
  obtain rfl : a = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
  rw [Category.assoc, ← p.pathMap.naturality_assoc, p.pathMap_eval,
    ← Category.assoc (U.cover.path.map _ _ _), ← Category.assoc,
    constantPath_eval, constantPath_eval, markedSimplex, markedSimplex, Category.assoc,
    p.naturality, ← Category.assoc, hp]

variable {U} {V : SpecialHypercover x} (a b : U ⟶ V)

/-- The image of the marking is the pair of endpoints of the distinguished path. -/
theorem constantPath_pair :
    U.lift ≫ (Hypercover.pair V.cover V.cover a.map.down b.map.down).app 0 trivial =
      V.constantPath ≫ V.cover.pathEndpoints.app 0 trivial := by
  apply V.cover.product_ext V.cover
  · rw [Category.assoc, Category.assoc, Hypercover.pair_fst, Hypercover.pathEndpoints,
      Hypercover.pair_fst]
    exact a.w.trans (V.constantPath_endpoint 0).symm
  · rw [Category.assoc, Category.assoc, Hypercover.pair_snd, Hypercover.pathEndpoints,
      Hypercover.pair_snd]
    exact b.w.trans (V.constantPath_endpoint 1).symm

/-- The homotopy equalizer marked by the constant path. -/
def homotopyEqualizer : SpecialHypercover x where
  cover := Hypercover.homotopyEqualizer a.map.down b.map.down
  lift := pullback.lift U.lift V.constantPath (constantPath_pair a b)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.over

/-- Projection to the source, a special map. -/
def equalizerMap : homotopyEqualizer a b ⟶ U :=
  ⟨⟨Hypercover.equalizerMap a.map.down b.map.down⟩,
    Hypercover.isSpecial_equalizerMap a.map.down b.map.down, pullback.lift_fst _ _ _⟩

/-- The path component preserves the distinguished lift. -/
theorem equalizerPath_lift :
    (homotopyEqualizer a b).lift ≫
      (Hypercover.equalizerPath a.map.down b.map.down).app 0 trivial = V.constantPath :=
  pullback.lift_snd _ _ _

/-- A map sending the lift to the constant path fixes all marked simplices
after evaluation at an arbitrary interval simplex. -/
theorem pathEval_marked {E : SpecialHypercover x}
    (p : E.cover.toEtaleDiagram.Hom V.cover.path (𝟙 X))
    (hp : E.lift ≫ p.app 0 trivial = V.constantPath) (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    E.markedSimplex n ≫ p.app n trivial ≫ V.cover.pathEval n d = V.markedSimplex n := by
  rw [markedSimplex, Category.assoc, p.naturality_assoc, ← Category.assoc,
    hp, constantPath_eval]

/-- The homotopy equalizing the two composites fixes the marking. -/
def equalizerHomotopy : Homotopy (equalizerMap a b ≫ a) (equalizerMap a b ≫ b) where
  hom := (Hypercover.equalizerHomotopy a.map.down b.map.down).changeBase (Category.id_comp _)
  marked := pathEval_marked (V := V) (E := homotopyEqualizer a b)
    (Hypercover.equalizerPath a.map.down b.map.down) (equalizerPath_lift a b)

end SpecialHypercover

namespace SpecialHR

open SpecialHypercover

/-- The homotopy category of marked hypercovers with special maps is cofiltered. -/
instance (x : T ⟶ X) : IsCofiltered (SpecialHR x) where
  nonempty := ⟨(quotient x).obj (const x)⟩
  cone_objs U V := ⟨(quotient x).obj (fiberProduct U.as.toBase V.as.toBase),
    (quotient x).map (fst U.as.toBase V.as.toBase),
    (quotient x).map (snd U.as.toBase V.as.toBase), trivial⟩
  cone_maps U V a b := by
    obtain ⟨r, rfl⟩ := exists_map a
    obtain ⟨s, rfl⟩ := exists_map b
    refine ⟨(quotient x).obj (homotopyEqualizer r s), (quotient x).map (equalizerMap r s), ?_⟩
    rw [← (quotient x).map_comp, ← (quotient x).map_comp]
    exact CategoryTheory.Quotient.sound _ ⟨equalizerHomotopy r s⟩

end SpecialHR

end EtaleHomotopy
