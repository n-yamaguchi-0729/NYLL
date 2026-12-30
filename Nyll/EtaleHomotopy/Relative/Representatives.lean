/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MapOver
public import Nyll.EtaleHomotopy.Relative.PointedHomotopy

/-!
# Independence of pointed representatives

Given two marked morphisms over a fixed base map, pull back the path
object over their pair. The marked point of the new source is specified
by a constant path. Thus the resulting pointed maps represent the same
morphism to the given target stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover.MapOver

variable {T X Y : Scheme.{u}} {x : T ⟶ X} {y : T ⟶ Y} {f : X ⟶ Y}
  {U W : SpecialHypercover x} {V : SpecialHypercover y}
  (a b : U.MapOver V f)

/-- The constant path at the marked point is compatible with both maps. -/
theorem pair_path :
    U.lift ≫ (Hypercover.pair V.cover V.cover a.map b.map).app 0 trivial =
      V.constantPath ≫ V.cover.pathEndpoints.app 0 trivial := by
  apply V.cover.product_ext V.cover
  · rw [Category.assoc, Category.assoc, Hypercover.pair_fst, Hypercover.pathEndpoints,
      Hypercover.pair_fst]
    exact a.w.trans (V.constantPath_endpoint 0).symm
  · rw [Category.assoc, Category.assoc, Hypercover.pair_snd, Hypercover.pathEndpoints,
      Hypercover.pair_snd]
    exact b.w.trans (V.constantPath_endpoint 1).symm

/-- A marked hypercover over the source on which the maps become homotopic. -/
def equalizer : SpecialHypercover x where
  cover := Hypercover.homotopyEqualizer a.map b.map
  lift := pullback.lift U.lift V.constantPath (a.pair_path b)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.over

/-- The refining special map. -/
def equalizerMap : a.equalizer b ⟶ U :=
  ⟨⟨Hypercover.equalizerMap a.map b.map⟩, Hypercover.isSpecial_equalizerMap a.map b.map,
    pullback.lift_fst _ _ _⟩

/-- The lift is the constant path under the path projection. -/
theorem equalizer_path :
    (a.equalizer b).lift ≫ (Hypercover.equalizerPath a.map b.map).app 0 trivial =
      V.constantPath :=
  pullback.lift_snd _ _ _

/-- The homotopy on the new source preserves the marked vertex in each degree. -/
theorem equalizer_marked (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    (a.equalizer b).markedSimplex n ≫ (Hypercover.equalizerHomotopy a.map b.map).app n d =
      V.markedSimplex n := by
  let p := Hypercover.equalizerPath a.map b.map
  let c := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  let m := V.cover.path.map c trivial trivial ≫ V.cover.pathEval n d
  have e := p.naturality_assoc c trivial trivial (V.cover.pathEval n d)
  calc
    _ = (a.equalizer b).lift ≫ (a.equalizer b).cover.map c trivial trivial ≫
          p.app n trivial ≫ V.cover.pathEval n d := Category.assoc _ _ _
    _ = (a.equalizer b).lift ≫ p.app 0 trivial ≫ m := congrArg ((a.equalizer b).lift ≫ ·) e
    _ = ((a.equalizer b).lift ≫ p.app 0 trivial) ≫ m := (Category.assoc _ _ _).symm
    _ = V.constantPath ≫ m := congrArg (· ≫ m) (a.equalizer_path b)
    _ = V.markedSimplex n := V.constantPath_eval n d

variable (t : T)

/-- The two pointed maps become homotopic after this refinement. -/
def equalizerHomotopy :
    PointedSSet.Homotopy ((a.refine (a.equalizerMap b)).pointed t)
      ((b.refine (a.equalizerMap b)).pointed t) where
  hom := (Hypercover.equalizerHomotopy a.map b.map).components
  marked := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact congrArg (fun r : T ⟶ V.cover.simplicial.obj n => ConnectedComponents.mk (r t))
      (a.equalizer_marked b n.unop.len (SSet.stdSimplex.objEquiv z.2))

/-- For fixed source and target stages, both maps represent the same class. -/
theorem asStage_eq_same : a.asStage t = b.asStage t := by
  rw [← a.asStage_refine t (a.equalizerMap b), ← b.asStage_refine t (a.equalizerMap b)]
  exact congrArg ((SpecialHR.proType x t).stage ((SpecialHR.quotient x).obj (a.equalizer b)))
    (a.equalizerHomotopy b t).map_eq

/-- Independence of the chosen source stage and of the representative over the base map. -/
theorem asStage_eq (c : W.MapOver V f) : a.asStage t = c.asStage t :=
  (a.asStage_refine t (fst U.toBase W.toBase)).symm.trans
    (((a.refine (fst U.toBase W.toBase)).asStage_eq_same
      (c.refine (snd U.toBase W.toBase)) t).trans (c.asStage_refine t (snd U.toBase W.toBase)))

end EtaleHomotopy.SpecialHypercover.MapOver
