/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedDiagram
public import Nyll.EtaleHomotopy.Descent.RefinementRigid
public import Nyll.EtaleHomotopy.TopologicalType.Pointed

/-!
# Pointing rigid hypercovers and refining a vertex cover

The marked lifts of a rigid hypercover define a pointed ordinary
hypercover. Given any étale cover of the base vertices, first pull it
back to the diagonal vertices of a rigid stage. The rigid refinement
theorem at bidegree `(0,0)` then gives a finer rigid stage lying over
the prescribed cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedBase

variable {P : PointFamily.{u}} {i : P.ι} (X : PointedBase P i)

/-- The marked point expressed in the underlying simplicial scheme. -/
def basePoint : P.spec i ⟶ X.right.obj _⦋0⦌ := X.hom

/-- The ordinary hypercover with its designated lift over the fixed geometric point. -/
def pointedCover (U : HRR P X.right.obj) : PointedHypercover X.basePoint :=
  ⟨HRR.ordinary X.right U, X.lift U, X.lift_augmentation U⟩

/-- Forget all rigid markings except the lift of the fixed geometric point. -/
def pointedCovers : HRR P X.right.obj ⥤ PointedHypercover X.basePoint where
  obj U := X.pointedCover U
  map {U V} a := ⟨(HRR.forget X.right).map a, by
    have e := ((HRR.overId a).app (op ⦋0⦌)).vertex_app trivial X.hom
    exact e.trans (congrArg ((V.row (op ⦋0⦌)).vertex trivial) (Category.comp_id _))⟩
  map_id U := Subtype.ext ((HRR.forget X.right).map_id U)
  map_comp a b := Subtype.ext ((HRR.forget X.right).map_comp a b)

/-- The canonical comparison functor to the category of pointed homotopy classes. -/
def toPointedHR : HRR P X.right.obj ⥤ PointedHR X.basePoint :=
  X.pointedCovers ⋙ PointedHR.quotient _

/-- A prescribed étale cover of the base vertices can be refined by
the diagonal vertices of a rigid stage. -/
theorem coversVertices : PointedHypercover.CoversVertices (X.pointedCover) := by
  intro V p hp hsurj
  let U : HRR P X.right.obj := Classical.choice (HRR.nonempty P X.right.obj)
  let A := ((HRR.ordinary X.right U).row (op ⦋0⦌)).levelOpen 0
  let q := pullback.fst A.hom p
  let B := Scheme.Etale.mk (q ≫ A.hom)
  let b : B ⟶ A := MorphismProperty.Over.homMk q rfl
  have : Surjective b.left := inferInstanceAs (Surjective (pullback.fst A.hom p))
  obtain ⟨W, _, a, _⟩ :=
    HRR.exists_rigid_level_refinement X.right U (s := op ⦋0⦌) (n := 0) b
  refine ⟨W, a.left ≫ pullback.snd A.hom p, ?_⟩
  erw [Category.assoc, ← pullback.condition]
  exact a.w

/-- The entire pointed homotopy category also has the vertex covering property. -/
theorem all_coversVertices :
    PointedHypercover.CoversVertices (fun U : PointedHR X.basePoint ↦ U.as) :=
  PointedHypercover.CoversVertices.of_comp _ X.toPointedHR.obj X.coversVertices

end EtaleHomotopy.PointedBase
