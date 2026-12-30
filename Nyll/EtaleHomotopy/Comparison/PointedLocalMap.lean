/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedLocalComparison

/-!
# The pointed comparison on representatives

At every rigid refinement, the comparison uses the same simplicial set
with its pulled-back local system. The only change is the identification
of that system with the one obtained from the chosen representative of
the homotopy class. This identification is fixed on the marked fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Comparison PointedHypercover

variable {P : PointFamily.{u}} {i : P.ι}

namespace PointedHR

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  [(components.obj X).IsPreconnected] {x : P.spec i ⟶ X _⦋0⦌}
  {U : PointedHypercover x} {L : LocalSystem (components.obj U.cover.diagonal) Ab.{u}}

/-- The local cohomology diagram is independent of the model. -/
theorem localDiagram_eq (M N : AbelianSystemModel U.cover L) (n : ℕ) :
    localDiagram (U := U) M n = localDiagram (U := U) N n := by
  refine Functor.hext (fun _ ↦ rfl) fun R S f ↦ heq_of_eq ?_
  obtain ⟨g, hg⟩ := exists_map f.unop.left
  have hd := M.refinementIso_marked (g ≫ chosenRefinement R.unop)
    (chosenRefinement S.unop)
  exact (localDiagram_map M n f.unop g hg _ hd).trans
    (localDiagram_map N n f.unop g hg _ hd).symm

end PointedHR

namespace PointedBase

variable (X : PointedBase P i) {U V : HRR P X.right.obj}
  {L : LocalSystem ((HRR.diagram X.right).obj U) Ab.{u}}
  (M : AbelianSystemModel (HRR.ordinary X.right U) L) (n : ℕ) (a : V ⟶ U)

/-- The chosen representative of the pointed refinement of a rigid stage. -/
abbrev sliceRefinement : X.pointedCover V ⟶ X.pointedCover U :=
  PointedHR.chosenRefinement (U := X.pointedCover U)
    ((Over.post X.toPointedHR).obj (Over.mk a))

/-- The comparison of the two versions of the local system at a rigid stage. -/
theorem rigidDiagramIso_app :
    (X.rigidDiagramIso M n).hom.app (op (Over.mk a)) =
      (liftedLocalCohomology _ n).map
        (M.refinementIso ((X.pointedCovers.map a).val) (X.sliceRefinement a).val).hom := by
  let b := (X.pointedCovers.map a).val
  let c := (X.sliceRefinement a).val
  change (M.sectionIso b n).hom ≫ (M.sectionIso c n).inv = _
  exact (Iso.comp_inv_eq _).mpr (M.sectionIso_reframe b c n).symm

/-- On a class at a stage, the map is the canonical pointed identification
followed by the inclusion of the same stage into the pointed colimit. -/
theorem ι_localComparison [(components.obj X.right.obj).IsPreconnected]
    (d : L.pullback ((HRR.diagram X.right).map a) ≅
      L.pullback (components.map (X.sliceRefinement a).val.down.diagonal))
    (hd : LocalSystem.IsMarkedIso (PointedHypercover.map_vertex (X.pointedCovers.map a))
      (PointedHypercover.map_vertex (X.sliceRefinement a)) d) :
    ProSSet.localCohomologyι (EtaleHomotopy.etaleType X.right) U n L a ≫
        X.localComparison M n =
      (liftedLocalCohomology _ n).map d.hom ≫ colimit.ι (X.pointedLocalDiagram M n)
        (op ((Over.post X.toPointedHR).obj (Over.mk a))) := by
  have := (X.pointedCovers.obj V).preconnected
  have he := M.refinementIso_marked (X.pointedCovers.map a) (X.sliceRefinement a)
  have h := LocalSystem.IsMarkedIso.unique _ _ hd he
  refine (colimit.ι_map_assoc (X.rigidDiagramIso M n).hom (op (Over.mk a))
    (colimit.pre (X.pointedLocalDiagram M n) (Over.post (X := U) X.toPointedHR).op)).trans ?_
  erw [colimit.ι_pre, rigidDiagramIso_app, h]
  rfl

end PointedBase

end EtaleHomotopy
