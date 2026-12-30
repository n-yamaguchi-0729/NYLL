/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Stage
public import Nyll.EtaleHomotopy.Cech.Functor

/-!
# Natural comparison from the étale to the Čech topological type

For each rigid covering we choose its extension by terminal matching covers.
The canonical map to the Čech nerve gives a strict comparison of pro-simplicial
sets. Its components are independent of the chosen hypercover mapping to the
covering, and hence the resulting pro-morphism is natural in the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y : P.Base}

namespace HRR

variable {U U' : HRR P X.obj} {A : RC P Y.obj} {f : X.obj ⟶ Y.obj}

/-- Refining the source hypercover does not change the class of a Čech comparison. -/
theorem toCechStage_refine (φ : U.vertices.OverHom A f) (i : U' ⟶ U) :
    (etaleType X).stage U'
        (toCechStage (RC.precomp (verticesMap (overId i)) φ)) =
      (etaleType X).stage U (toCechStage φ) := by
  let e := Category.id_comp f
  have h : toCechStage (RC.precomp (verticesMap (overId i)) φ) =
      (diagram X).map i ≫ toCechStage φ :=
    (toCechStage_changeBase ((verticesMap (overId i)).comp φ) e).trans
      (toCechStage_pre (overId i) φ)
  rw [h]
  exact (etaleType X).stage_refine i (toCechStage φ)

/-- Two maps to a covering over the same base map determine the same class. -/
theorem toCechStage_eq (φ : U.vertices.OverHom A f) (ψ : U'.vertices.OverHom A f) :
    (etaleType X).stage U (toCechStage φ) = (etaleType X).stage U' (toCechStage ψ) := by
  obtain ⟨R, ⟨i⟩, ⟨j⟩⟩ := exists_refinement U U'
  have e : RC.precomp (verticesMap (overId i)) φ =
      RC.precomp (verticesMap (overId j)) ψ := Subsingleton.elim _ _
  rw [← toCechStage_refine φ i, ← toCechStage_refine ψ j, e]

end HRR

/-- Strict comparison using rigid extension as the index functor. -/
def etaleToCechStrict (X : P.Base) : Pro.Strict (etaleType X) (cechType X) where
  index := RC.extension P X.obj
  map :=
    { app := fun V => HRR.toCechStage (X := X) (Y := X) (RC.overId V.extendProj)
      naturality := fun V W i => HRR.toCechStage_naturality (X := X) (Y := X)
        (RC.overId V.extendProj) (RC.overId W.extendProj) ((RC.extension P X.obj).map i) i }

/-- The canonical map from the étale to the Čech topological type. -/
def etaleToCech (X : P.Base) : etaleType X ⟶ cechType X := (etaleToCechStrict X).toHom

theorem etaleToCech_app (X : P.Base) (V : RC P X.obj) :
    (etaleToCech X).app V = (etaleType X).stage V.extend
      (HRR.toCechStage (X := X) (Y := X) (RC.overId V.extendProj)) := rfl

/-- The component at a rigid covering can be computed on any rigid hypercover
whose vertices refine that covering. -/
theorem etaleToCech_app_of_refinement {U : HRR P X.obj} {V : RC P X.obj}
    (φ : U.vertices ⟶ V) :
    (etaleToCech X).app V = (etaleType X).stage U
      (HRR.toCechStage (X := X) (Y := X) (RC.overId φ)) :=
  HRR.toCechStage_eq (X := X) (Y := X) (RC.overId V.extendProj) (RC.overId φ)

/-- The component at the vertex cover is represented by the canonical diagonal map. -/
theorem etaleToCech_app_vertices (X : P.Base) (U : HRR P X.obj) :
    (etaleToCech X).app U.vertices =
      (etaleType X).stage U ((HRR.toCechStages X).app U) :=
  etaleToCech_app_of_refinement (X := X) (𝟙 U.vertices)

@[reassoc]
theorem etaleToCech_naturality (f : X ⟶ Y) :
    etaleTypeMap f ≫ etaleToCech Y = etaleToCech X ≫ cechTypeMap f := by
  refine Pro.Hom.ext fun (V : RC P Y.obj) => ?_
  let φ := HRR.pullMap f.hom V.extend
  let ψ := RC.overId V.extendProj
  let a := RC.overId (RC.pull f.hom V).extendProj
  let b := RC.pullMap f.hom V
  let l := ((HRR.verticesMap φ).comp ψ).changeBase (Category.comp_id _)
  let r := (a.comp b).changeBase (Category.id_comp _)
  have h := HRR.toCechStage_eq (X := X) (Y := Y) l r
  dsimp only [l, r] at h
  rw [HRR.toCechStage_changeBase, HRR.toCechStage_changeBase,
    HRR.toCechStage_pre, HRR.toCechStage_post] at h
  exact h

/-- The comparison as a natural transformation on admissible simplicial schemes. -/
def etaleToCechNatural (P : PointFamily.{u}) :
    etaleTopologicalType P ⟶ cechTopologicalType P where
  app := etaleToCech
  naturality _ _ := etaleToCech_naturality

end EtaleHomotopy
