/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Index
public import Mathlib.CategoryTheory.Limits.Final

/-!
# The right adjoint to evaluation

Take a rigid product over the finitely many operators from each base
degree to the selected degree. The resulting right adjoint proves the
initiality used in the proof of Friedlander, Corollary 4.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X : SimplicialObject Scheme.{u}}
  [LocallyNoetherianLevels X] {s : SimplexCategoryᵒᵖ}

/-- Description of the rows of the right adjoint. -/
def IsCoextension (U : HRR P X) (V : RigidIndex P (X.obj s)) : Prop :=
  ∀ t, (U.row t).IsFamilyOver (fun _ : t ⟶ s => V.val) (fun a => X.map a)

theorem exists_coextension (V : RigidIndex P (X.obj s)) : ∃ U : HRR P X, U.IsCoextension V := by
  have aux (t : SimplexCategoryᵒᵖ) : ∃ R : RigidHypercover P (X.obj t),
      R.IsFamilyOver (fun _ : t ⟶ s => V.val) (fun a => X.map a) := by
    have := LocallyNoetherianLevels.level (X := X) t
    let : Finite (t ⟶ s) :=
      Finite.of_injective (fun a : t ⟶ s => a.unop) (by
        intro a b h
        exact Quiver.Hom.unop_inj h)
    exact RigidDiagram.exists_family_over _ (fun _ => V.pointed) _
  choose R h using aux
  refine ⟨{ row := R, map := ?_, pointed := fun t => (h t).pointed }, h⟩
  intro t t' b
  have := LocallyNoetherianLevels.level (X := X) t
  refine Classical.choice ((h t').lift _ (h t).pointed (X.map b) fun a => ?_)
  obtain ⟨φ⟩ := (h t).proj (b ≫ a)
  exact ⟨φ.changeBase (X.map_comp b a)⟩

variable {U : HRR P X} {V : RigidIndex P (X.obj s)}

/-- Restrict the coextension at the identity operator. -/
def IsCoextension.ε (h : U.IsCoextension V) : (evaluate P X s).obj U ⟶ V :=
  ⟨(Classical.choice ((h s).proj (𝟙 s))).changeBase (X.map_id _)⟩

/-- A map to the given row extends over all operators into that row. -/
def IsCoextension.lift (h : U.IsCoextension V) (W : HRR P X)
    (i : (evaluate P X s).obj W ⟶ V) : W ⟶ U := by
  refine ⟨fun t => ?_⟩
  have := LocallyNoetherianLevels.level (X := X) t
  refine Classical.choice ((h t).lift _ (W.pointed t) (𝟙 _) fun a => ?_)
  exact ⟨((W.map a).comp (RigidIndex.overId i)).changeBase
    ((Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable (P X s)

/-- Extend a rigid hypercover of one base degree to all degrees. -/
def coextend : RigidIndex P (X.obj s) ⥤ HRR P X where
  obj V := (exists_coextension V).choose
  map {U V} i := (exists_coextension V).choose_spec.lift _
    ((exists_coextension U).choose_spec.ε ≫ i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Evaluation is left adjoint to coextension. -/
def evaluationAdjunction : evaluate P X s ⊣ coextend P X s :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W V =>
        { toFun := (exists_coextension V).choose_spec.lift W
          invFun := fun i => (evaluate P X s).map i ≫ (exists_coextension V).choose_spec.ε
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (evaluate P X s).IsLeftAdjoint := ⟨_, ⟨evaluationAdjunction P X s⟩⟩

end HRR

end EtaleHomotopy
