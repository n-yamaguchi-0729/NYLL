/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricSquare
public import Nyll.EtaleHomotopy.Relative.PathResolution
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# The three fibers of a pointed étale type

This is the comparison diagram of Friedlander (1973), Proposition 2.2,
using the simplicial path model over the singular realization of the
target at each stage. Both maps between fibers lie over the source
after identifying the mapping path source with the original source.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHR

open RelativeHypercover

variable {X Y T : Scheme.{u}} (x : T ⟶ X) (f : X ⟶ Y) (t : T)

/-- The homotopy fiber of the relative étale type, modeled by paths
ending at the distinguished vertex of the singular realization. -/
def homotopyFiber : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  (Pro.map PairHomotopyCategory.homotopyFiber).obj (pairType x f t)

/-- The enlarged source given by the mapping path factorization. -/
def pathSource : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  (Pro.map PairHomotopyCategory.pathSource).obj (pairType x f t)

/-- The source comparison, induced by constant paths. -/
def pathSourceIso : SpecialHR.proType x t ≅ pathSource x f t :=
  sourceIso x f t ≪≫ (Pro.mapNatIso PairHomotopyCategory.sourcePathIso).app (pairType x f t)

/-- The canonical map from the naive to the homotopy fiber. -/
def naiveToHomotopy : naiveFiber x f t ⟶ homotopyFiber x f t :=
  (Pro.mapNatTrans PairHomotopyCategory.naiveToHomotopy).app (pairType x f t)

/-- The homotopy fiber projects to the enlarged source. -/
def homotopyToPathSource : homotopyFiber x f t ⟶ pathSource x f t :=
  (Pro.mapNatTrans PairHomotopyCategory.homotopyToPathSource).app (pairType x f t)

/-- The right square of the comparison of the three fibers. -/
theorem fiber_square :
    naiveToHomotopy x f t ≫ homotopyToPathSource x f t =
      naiveToSource x f t ≫ (pathSourceIso x f t).hom := by
  erw [naiveToSource, pathSourceIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun α => (Pro.mapNatTrans α).app (pairType x f t))
    PairHomotopyCategory.fiber_square

/-- Return from the enlarged source to the original étale type. -/
def homotopyToSource : homotopyFiber x f t ⟶ SpecialHR.proType x t :=
  homotopyToPathSource x f t ≫ (pathSourceIso x f t).inv

/-- The comparison of the two simplicial fibers is over the étale type of the source. -/
@[reassoc]
theorem naiveToHomotopy_comp :
    naiveToHomotopy x f t ≫ homotopyToSource x f t = naiveToSource x f t := by
  rw [homotopyToSource, ← Category.assoc, fiber_square, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

variable [PreconnectedSpace T]

/-- The induced comparison from the geometric fiber to the homotopy fiber. -/
def geometricToHomotopy : SpecialHR.proType (fiberPoint x f) t ⟶ homotopyFiber x f t :=
  geometricToNaive x f t ≫ naiveToHomotopy x f t

/-- The outer rectangle is the functorial morphism induced by the inclusion of the fiber. -/
theorem geometricToHomotopy_comp :
    geometricToHomotopy x f t ≫ homotopyToSource x f t =
      SpecialHR.proMapOver t (fiberPoint_incl x f) := by
  rw [geometricToHomotopy, Category.assoc, naiveToHomotopy_comp, geometricToNaive_comp]

end EtaleHomotopy.RelativeHR
