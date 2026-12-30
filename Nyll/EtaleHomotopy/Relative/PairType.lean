/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Type
public import Nyll.EtaleHomotopy.Relative.Pairs

/-!
# The pro-system of pointed simplicial pairs

Friedlander, *Fibrations in étale homotopy theory*, Definition 2.1.
The structure maps on connected components form a diagram of strict
pointed arrows. It descends to homotopy classes of pairs, preserving
the map on the two ends.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace RelativeHypercover

variable (t : T) {U V : RelativeHypercover x f}

/-- The pointed pair associated to a single relative hypercover. -/
def pair (U : RelativeHypercover x f) : PointedPair.{u} :=
  Arrow.mk (SpecialHypercover.stageMapOver (U := U.source) (V := U.target) t U.map U.w)

/-- A relative refinement induces a commuting square on components. -/
def pairMap (a : U ⟶ V) : U.pair t ⟶ V.pair t :=
  Arrow.homMk ((SpecialHypercover.stages t x).map a.source)
    ((SpecialHypercover.stages t (x ≫ f)).map a.target) (by
      apply Under.UnderMorphism.ext
      change components.map a.source.map.down.simplicial ≫ components.map V.map.simplicial =
        components.map U.map.simplicial ≫ components.map a.target.map.down.simplicial
      rw [← components.map_comp, ← components.map_comp]
      exact congrArg components.map (NatTrans.ext (funext fun n => a.square.w n.unop.len trivial)))

/-- The strict diagram of pointed pairs. -/
def pairs (x : T ⟶ X) (f : X ⟶ Y) : RelativeHypercover x f ⥤ PointedPair.{u} where
  obj U := U.pair t
  map a := pairMap t a
  map_id U := Arrow.hom_ext _ _ ((SpecialHypercover.stages t x).map_id U.source)
    ((SpecialHypercover.stages t (x ≫ f)).map_id U.target)
  map_comp a b := Arrow.hom_ext _ _
    ((SpecialHypercover.stages t x).map_comp a.source b.source)
    ((SpecialHypercover.stages t (x ≫ f)).map_comp a.target b.target)

/-- The two induced simplicial homotopies commute at every point of the interval. -/
def Homotopy.pair {a b : U ⟶ V} (H : Homotopy a b) :
    PointedPair.Homotopy (pairMap t a) (pairMap t b) where
  source := ⟨H.source.hom.components, H.source.components_marked t⟩
  target := ⟨H.target.hom.components, H.target.components_marked t⟩
  w := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    have e := congrArg schemeComponents.map (H.w n.unop.len (SSet.stdSimplex.objEquiv z.2))
    rw [schemeComponents.map_comp, schemeComponents.map_comp] at e
    exact ConcreteCategory.congr_hom e z.1

end RelativeHypercover

namespace RelativeHR

variable (x f) (t : T)

/-- Simultaneous pointed homotopy classes of the component maps. -/
def pairDiagram : RelativeHR x f ⥤ PairHomotopyCategory.{u} :=
  CategoryTheory.Quotient.lift _
    (RelativeHypercover.pairs t x f ⋙ PairHomotopyCategory.quotient)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ ⟨h.some.pair t⟩)

/-- The relative étale type in strict pointed pairs up to homotopy. -/
def pairType : Pro.{u + 1, u + 1} PairHomotopyCategory.{u} :=
  Pro.of (pairDiagram x f t)

/-- The source of each pair is the ordinary stage on the source scheme. -/
def sourceDiagramIso : source x f ⋙ SpecialHR.diagram x t ≅
    pairDiagram x f t ⋙ PairHomotopyCategory.source :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V a
    obtain ⟨b, rfl⟩ := exists_map a
    exact (Category.comp_id (pointedHomotopyType.map
      ((SpecialHypercover.stages t x).map b.source))).trans (Category.id_comp _).symm)

/-- The target of each pair is the ordinary stage on the target scheme. -/
def targetDiagramIso : target x f ⋙ SpecialHR.diagram (x ≫ f) t ≅
    pairDiagram x f t ⋙ PairHomotopyCategory.target :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V a
    obtain ⟨b, rfl⟩ := exists_map a
    exact (Category.comp_id (pointedHomotopyType.map
      ((SpecialHypercover.stages t (x ≫ f)).map b.target))).trans (Category.id_comp _).symm)

/-- Initiality identifies the source pro-system with the pointed type of the source. -/
def sourceIso : SpecialHR.proType x t ≅
    (Pro.map PairHomotopyCategory.source).obj (pairType x f t) :=
  @Pro.reindexIso _ _ (SpecialHR.proType x t) (RelativeHR x f) _ _ (source x f)
    (initial_source x f) ≪≫ Pro.ofIso (sourceDiagramIso x f t)

/-- Initiality identifies the target pro-system with the pointed type of the target. -/
def targetIso : SpecialHR.proType (x ≫ f) t ≅
    (Pro.map PairHomotopyCategory.target).obj (pairType x f t) :=
  @Pro.reindexIso _ _ (SpecialHR.proType (x ≫ f) t) (RelativeHR x f) _ _ (target x f)
    (initial_target x f) ≪≫ Pro.ofIso (targetDiagramIso x f t)

/-- The induced map of pointed étale homotopy types. -/
def proMap : SpecialHR.proType x t ⟶ SpecialHR.proType (x ≫ f) t :=
  (sourceIso x f t).hom ≫
    (Pro.ofFunctor _ _).map (Functor.whiskerLeft (pairDiagram x f t)
      PairHomotopyCategory.structureMap) ≫ (targetIso x f t).inv

end RelativeHR

end EtaleHomotopy
