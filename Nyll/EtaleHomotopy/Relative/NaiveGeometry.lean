/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.NaiveComponents

/-!
# From the geometric fiber diagram to the naive diagram

The projection of each geometric stage lands in the selected opens.
After taking components it is exactly the comparison of Proposition 2.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) [PreconnectedSpace T] (U : RelativeHypercover x f)

/-- Restrict the projection of the geometric stage to the selected source components. -/
def geometricToDiagram :
    U.geometricCover.toEtaleDiagram.Hom (U.naiveDiagram t) (fiberIncl x f) where
  app n _ := U.liftNaive t (U.geometricProjection.app n trivial) fun z => by
    rw [← Scheme.Hom.comp_apply, U.geometric_condition]
    exact congrArg (schemeComponents.map (U.target.markedSimplex n))
      (Subsingleton.elim (ConnectedComponents.mk (fiberProj x f (U.geometricCover.π n trivial z)))
        (ConnectedComponents.mk t))
  w n _ := by
    change _ ≫ (U.naiveOpen t n).ι ≫ U.source.cover.π n trivial = _
    rw [liftNaive_ι_assoc, EtaleDiagram.Hom.w]
  naturality {m n} d _ _ := by
    dsimp only [naiveDiagram]
    apply (cancel_mono (U.naiveOpen t m).ι).mp
    rw [Category.assoc, liftNaive_ι, Category.assoc, naiveOperator_ι, liftNaive_ι_assoc,
      EtaleDiagram.Hom.naturality]

@[reassoc]
theorem geometricToDiagram_ι (n : ℕ) :
    (U.geometricToDiagram t).app n trivial ≫ (U.naiveOpen t n).ι =
      U.geometricProjection.app n trivial :=
  IsOpenImmersion.lift_fac (U.naiveOpen t n).ι (U.geometricProjection.app n trivial) _

/-- The geometric morphism recovers the map on simplicial sets after taking components. -/
@[reassoc]
theorem geometricToDiagram_components :
    components.map (U.geometricToDiagram t).simplicial ≫ U.naiveComponents t =
      (U.toNaive t).right := by
  apply (U.pair t).fiber_ext
  rw [Category.assoc, naiveComponents_fst]
  have e : (U.geometricToDiagram t).simplicial ≫ (U.naiveInclusion t).simplicial =
      U.geometricProjection.simplicial :=
    NatTrans.ext (funext fun n => U.geometricToDiagram_ι t n.unop.len)
  exact ((components.map_comp _ _).symm.trans (congrArg components.map e)).trans
    (congrArg (fun k => k.right) (U.toNaive_inclusion t)).symm

variable {U} {V : RelativeHypercover x f}

theorem geometricToDiagram_naturality (a : U ⟶ V) (n : ℕ) :
    (geometricMap a).app n trivial ≫ (V.geometricToDiagram t).app n trivial =
      (U.geometricToDiagram t).app n trivial ≫ (naiveMap t a).app n trivial := by
  apply (cancel_mono (V.naiveOpen t n).ι).mp
  exact (Category.assoc _ _ _).trans
    ((congrArg ((geometricMap a).app n trivial ≫ ·) (V.geometricToDiagram_ι t n)).trans
      ((geometricMap_projection a n).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((U.geometricToDiagram t).app n trivial ≫ ·) (naiveMap_ι t a n)).trans
            (geometricToDiagram_ι_assoc t U n (a.source.map.down.app n trivial)))).symm))

end EtaleHomotopy.RelativeHypercover
