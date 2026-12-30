/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Continuous
public import Nyll.EtaleHomotopy.Pro.Slices.Cohomology
public import Nyll.EtaleHomotopy.Pro.Slices.Isomorphism

/-!
# Local coefficients pulled back from a fixed simplicial set

The continuous cohomology of the pullback to a pro-object over a
simplicial set is the extension of cohomology on the slice.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t u

namespace EtaleHomotopy.ProSSet

variable {S : SSet.{u}} {X Y Z : Pro.{w, t} SSet.{u}} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

variable (n : ℕ) (L : LocalSystem S AddCommGrpCat.{u})

/-- Cohomology with local coefficients on the slice over the base, with
values in the universe of the filtered colimit. -/
noncomputable def sliceCoefficients : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{max w u} :=
  (LocalSystem.overCohomology S _ n).obj L ⋙ AddCommGrpCat.uliftFunctor.{w}

/-- Comparing the colimit diagram on refinements with the cohomology
diagram of the pulled-back local system. -/
theorem localCohomologyDiagram_over (a : X.diagram.obj i ⟶ S) :
    (localCohomologyDiagram X i n).obj (L.pullback a) =
      (Pro.Slice.overStage X a).diagram.op ⋙ sliceCoefficients.{max w t} n L := by
  change ((Over.post X.diagram).op ⋙ (LocalSystem.overCohomology _ _ n).obj
    (L.pullback a)) ⋙ AddCommGrpCat.uliftFunctor.{max w t} = _
  rw [LocalSystem.overCohomology_pullback]
  rfl

/-- The continuous cohomology of the pulled-back system is canonically
the continuous extension of cohomology on the slice. -/
noncomputable def localCohomologyOverIso (a : X.diagram.obj i ⟶ S) :
    (localCohomology X i n).obj (L.pullback a) ≅
      Pro.Slice.value (sliceCoefficients.{max w t} n L) X a :=
  colim.mapIso (eqToIso (localCohomologyDiagram_over n L a))

end EtaleHomotopy.ProSSet
