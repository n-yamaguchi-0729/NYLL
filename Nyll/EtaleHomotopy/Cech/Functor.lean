/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Diagram
public import Nyll.EtaleHomotopy.TopologicalType.Functor

/-!
# The Čech topological type

Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 4.4.
Rigid base change specifies a strict morphism of cofiltered systems. For
computing its component at a given covering one may use any rigid map to
that covering over the same base morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y Z : P.Base}

/-- The Čech topological type, indexed by the category of rigid coverings. -/
def cechType (X : P.Base) : ProSSet.{u} := Pro.of (RC.diagram X)

/-- Stage maps induced by rigid morphisms over one base map form a natural transformation. -/
def RC.comparison {f : X.obj ⟶ Y.obj} (a : RC P Y.obj ⥤ RC P X.obj)
    (φ : ∀ V, (a.obj V).OverHom V f) : a ⋙ RC.diagram X ⟶ RC.diagram Y where
  app V := RC.stageMap (φ V)
  naturality V V' i := RC.stageMap_naturality (φ V) (φ V') (a.map i) i

/-- The strict map on Čech systems given by rigid pullback. -/
def cechTypeStrictMap (f : X ⟶ Y) : Pro.Strict (cechType X) (cechType Y) where
  index := RC.baseChange P f.hom
  map := RC.comparison (X := X) (Y := Y) (RC.baseChange P f.hom) (RC.pullMap f.hom)

/-- The induced map of Čech topological types. -/
def cechTypeMap (f : X ⟶ Y) : cechType X ⟶ cechType Y := (cechTypeStrictMap f).toHom

theorem cechTypeMap_app (f : X ⟶ Y) (V : RC P Y.obj) :
    (cechTypeMap f).app V = (cechType X).stage (RC.pull f.hom V)
      (RC.stageMap (X := X) (Y := Y) (RC.pullMap f.hom V)) := rfl

/-- A rigid morphism over the given base map computes that component. -/
theorem cechTypeMap_app_of_over {f : X ⟶ Y} {U : RC P X.obj} {V : RC P Y.obj}
    (φ : U.OverHom V f.hom) :
    (cechTypeMap f).app V = (cechType X).stage U (RC.stageMap (X := X) (Y := Y) φ) := by
  let i := RC.toPull φ
  let ψ := RC.pullMap f.hom V
  have e : RC.precomp i ψ = φ := Subsingleton.elim _ _
  have h := RC.stageMap_precomp (X := X) (Y := Y) i ψ
  rw [e] at h
  rw [h]
  exact ((cechType X).stage_refine i (RC.stageMap (X := X) (Y := Y) ψ)).symm

/-- Functoriality is independent of the functor chosen to represent pullback. -/
theorem cechTypeMap_eq (f : X ⟶ Y) (a : RC P Y.obj ⥤ RC P X.obj)
    (φ : ∀ V, (a.obj V).OverHom V f.hom) :
    cechTypeMap f = Pro.strict a (RC.comparison a φ) := by
  apply Pro.Hom.ext
  intro V
  exact cechTypeMap_app_of_over (f := f) (φ V)

@[simp]
theorem cechTypeMap_id (X : P.Base) : cechTypeMap (𝟙 X) = 𝟙 (cechType X) := by
  apply Pro.Hom.ext
  intro U
  exact (cechTypeMap_app_of_over (f := 𝟙 X) (RC.id U)).trans
    (congrArg ((cechType X).stage U) (RC.stageMap_id (X := X) U))

theorem cechTypeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    cechTypeMap (f ≫ g) = cechTypeMap f ≫ cechTypeMap g := by
  apply Pro.Hom.ext
  intro W
  let φ := RC.pullMap f.hom (RC.pull g.hom W)
  let ψ := RC.pullMap g.hom W
  exact (cechTypeMap_app_of_over (f := f ≫ g) (φ.comp ψ)).trans
    (congrArg ((cechType X).stage (RC.pull f.hom (RC.pull g.hom W)))
      (RC.stageMap_comp (X := X) (Y := Y) (Z := Z) φ ψ))

/-- The functor of Čech topological types for a fixed family of geometric points. -/
def cechTopologicalType (P : PointFamily.{u}) : P.Base ⥤ ProSSet.{u} where
  obj := cechType
  map := cechTypeMap
  map_id := cechTypeMap_id
  map_comp := cechTypeMap_comp

end EtaleHomotopy
