/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricHomotopy
public import Nyll.EtaleHomotopy.Relative.FiberHomotopy
public import Nyll.EtaleHomotopy.Relative.PairType

/-!
# From the geometric fiber to the naive fiber

At a relative hypercover all components of its geometric stage map to
the distinguished component of the target in every degree. The induced
map to the naive fiber is natural for special squares. It therefore
passes to the inverse system indexed by relative homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace RelativeHypercover

variable (t : T) (U : RelativeHypercover x f)

/-- The marked simplicial map from components of a geometric stage to
components of the original source stage. -/
def projectionMap : U.geometricStage.stage t ⟶ (U.pair t).left :=
  SpecialHypercover.stageMapOver (U := U.geometricStage) (V := U.source)
    t U.geometricProjection U.geometricLift_projection

variable [PreconnectedSpace T]

/-- The map of the geometric stage lands in the ordinary simplicial fiber. -/
theorem projectionMap_condition :
    (U.projectionMap t).right ≫ (U.pair t).hom.right =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (U.pair t).right.hom := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  have e := congrArg schemeComponents.map (U.geometric_condition n.unop.len)
  rw [schemeComponents.map_comp, schemeComponents.map_comp, schemeComponents.map_comp] at e
  refine (ConcreteCategory.congr_hom e z).trans ?_
  exact congrArg (schemeComponents.map (U.target.markedSimplex n.unop.len))
    (Subsingleton.elim _ (ConnectedComponents.mk t))

/-- The map to the strict simplicial fiber at a relative stage. -/
def toNaive : U.geometricStage.stage t ⟶ (U.pair t).naiveFiber :=
  (U.pair t).fiberLift (U.projectionMap t) _ (U.projectionMap_condition t)

@[reassoc]
theorem toNaive_inclusion :
    U.toNaive t ≫ (U.pair t).fiberInclusion = U.projectionMap t :=
  (U.pair t).fiberLift_inclusion _ _ _

variable {U} {V : RelativeHypercover x f}

omit [PreconnectedSpace T] in
/-- The projection of the geometric stage is natural on pointed simplicial sets. -/
theorem projectionMap_naturality (a : U ⟶ V) :
    (SpecialHypercover.stages t (fiberPoint x f)).map (geometricRefinement a) ≫
        V.projectionMap t =
      U.projectionMap t ≫ (pairMap t a).left := by
  apply Under.UnderMorphism.ext
  change components.map (geometricMap a).simplicial ≫
      components.map V.geometricProjection.simplicial =
    components.map U.geometricProjection.simplicial ≫ components.map a.source.map.down.simplicial
  rw [← components.map_comp, ← components.map_comp]
  exact congrArg components.map
    (NatTrans.ext (funext fun n => geometricMap_projection a n.unop.len))

/-- The induced maps to naive fibers commute with the transition maps. -/
theorem toNaive_naturality (a : U ⟶ V) :
    (SpecialHypercover.stages t (fiberPoint x f)).map (geometricRefinement a) ≫
        V.toNaive t =
      U.toNaive t ≫ PointedPair.fiberMap (pairMap t a) := by
  suffices ∀ (P : PointedPair.{u}) (K : PointedSSet.{u}) (r s : K ⟶ P.naiveFiber),
      r ≫ P.fiberInclusion = s ≫ P.fiberInclusion → r = s by
    apply this (V.pair t)
    erw [Category.assoc, Category.assoc, PointedPair.fiberMap_inclusion, toNaive_inclusion,
      toNaive_inclusion_assoc, projectionMap_naturality]
  intro P K r s h
  exact Under.UnderMorphism.ext (P.fiber_ext
    (congrArg (fun c : K ⟶ P.left => c.right) h))

end RelativeHypercover

namespace RelativeHR

open RelativeHypercover

variable (x f) (t : T) [PreconnectedSpace T]

/-- The geometric comparison on the relative indexing category. -/
def geometricComparison :
    geometric x f ⋙ SpecialHR.diagram (fiberPoint x f) t ⟶
      pairDiagram x f t ⋙ PairHomotopyCategory.naiveFiber where
  app U := pointedHomotopyType.map (U.as.toNaive t)
  naturality U V a := by
    obtain ⟨b, rfl⟩ := exists_map a
    exact (pointedHomotopyType.map_comp _ _).symm.trans
      ((congrArg pointedHomotopyType.map (toNaive_naturality t b)).trans
        (pointedHomotopyType.map_comp _ _))

/-- The naive fiber of the relative étale type. -/
def naiveFiber : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  (Pro.map PairHomotopyCategory.naiveFiber).obj (pairType x f t)

/-- The canonical map from the pointed étale type of the geometric fiber
to the naive fiber. -/
def geometricToNaive : SpecialHR.proType (fiberPoint x f) t ⟶ naiveFiber x f t :=
  Pro.strict (geometric x f) (geometricComparison x f t)

/-- The canonical map to the pointed étale type of the source scheme. -/
def naiveToSource : naiveFiber x f t ⟶ SpecialHR.proType x t :=
  (Pro.ofFunctor _ _).map (Functor.whiskerLeft (pairDiagram x f t)
    PairHomotopyCategory.fiberInclusion) ≫ (sourceIso x f t).inv

end RelativeHR

end EtaleHomotopy
