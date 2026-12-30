/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.RealizedSystem
public import Nyll.EtaleHomotopy.Comparison.PointedLocalMap

/-!
# The local coefficient comparison of Proposition 6.3

On a connected locally noetherian simplicial scheme, every small
abelian coefficient system on a rigid stage admits a realization.
Consequently reindexing to pointed hypercovers induces an isomorphism
in every degree, for every such system.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Comparison

variable {P : PointFamily.{u}} {i : P.ι}

/-- Continuous pointed hypercover cohomology for arbitrary coefficients
specified at the stage `U`. Its diagram is independent of the sheaf model
by `PointedHR.localDiagram_eq`. -/
def PointedHR.localCohomology {X : SimplicialObject Scheme.{u}}
    [LocallyNoetherianLevels X] [(components.obj X).IsConnected]
    {x : P.spec i ⟶ X _⦋0⦌} (U : PointedHypercover x)
    (L : LocalSystem (components.obj U.cover.diagonal) Ab.{u}) (n : ℕ) : Ab.{u + 1} :=
  colimit (PointedHR.localDiagram (U := U) (AbelianSystemModel.nonempty U.cover L).some n)

namespace PointedBase

variable (X : PointedBase P i) [(components.obj X.right.obj).IsConnected]
  (U : HRR P X.right.obj) (L : LocalSystem ((HRR.diagram X.right).obj U) Ab.{u}) (n : ℕ)

/-- The map induced by reindexing rigid hypercovers as pointed hypercovers. -/
def localCoefficientComparison :
    (ProSSet.localCohomology (EtaleHomotopy.etaleType X.right) U n).obj L ⟶
      PointedHR.localCohomology (X.pointedCover U) L n :=
  X.localComparison (AbelianSystemModel.nonempty (HRR.ordinary X.right U) L).some n

/-- The local coefficient assertion of the cohomological criterion for 6.3. -/
theorem isIso_localCoefficientComparison : IsIso (X.localCoefficientComparison U L n) :=
  X.isIso_localComparison (AbelianSystemModel.nonempty (HRR.ordinary X.right U) L).some n

/-- On representatives the comparison is the identity of the stage, with
the unique change of coefficients fixing the fiber over the marked vertex. -/
theorem ι_localCoefficientComparison {V : HRR P X.right.obj} (a : V ⟶ U)
    (d : L.pullback ((HRR.diagram X.right).map a) ≅
      L.pullback (components.map (X.sliceRefinement a).val.down.diagonal))
    (hd : LocalSystem.IsMarkedIso (PointedHypercover.map_vertex (X.pointedCovers.map a))
      (PointedHypercover.map_vertex (X.sliceRefinement a)) d) :
    ProSSet.localCohomologyι (EtaleHomotopy.etaleType X.right) U n L a ≫
        X.localCoefficientComparison U L n =
      (liftedLocalCohomology _ n).map d.hom ≫ colimit.ι
        (X.pointedLocalDiagram (AbelianSystemModel.nonempty (HRR.ordinary X.right U) L).some n)
        (op ((Over.post X.toPointedHR).obj (Over.mk a))) :=
  X.ι_localComparison (AbelianSystemModel.nonempty (HRR.ordinary X.right U) L).some n a d hd

end PointedBase

end EtaleHomotopy
