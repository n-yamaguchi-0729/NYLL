/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Hypercover
public import Nyll.EtaleHomotopy.Tensor.Operators

/-!
# The universal row for the right adjoint

We refine simultaneously over the nondegenerate pairs of operators and
simplices. Factoring an arbitrary pair through a nondegenerate one then
provides all projections without further products or any compatibility
choices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X : SimplicialObject Scheme.{u}} {K : SSet.{u}}
  {s t r : SimplexCategoryᵒᵖ}

/-- Follow an operator in the base and then enter the copy specified by the label. -/
def atSimplex (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) (a : s ⟶ t) (b : K.obj t) :
    X.obj s ⟶ (tensorScheme X K).obj t :=
  X.map a ≫ Copies.ι (X.obj t) b

@[reassoc (attr := simp)]
theorem atSimplex_id (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) (b : K.obj s) :
    atSimplex X K (𝟙 s) b = Copies.ι (X.obj s) b := by
  erw [atSimplex, X.map_id, Category.id_comp]

@[reassoc]
theorem atSimplex_comp (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) (a : s ⟶ t) (d : t ⟶ r)
    (b : K.obj r) : atSimplex X K (a ≫ d) b = X.map a ≫ atSimplex X K d b := by
  erw [atSimplex, X.map_comp, Category.assoc]

@[reassoc]
theorem atSimplex_map (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) (a : s ⟶ t) (b : K.obj t)
    (d : t ⟶ r) :
    atSimplex X K a b ≫ (tensorScheme X K).map d = atSimplex X K (a ≫ d) (K.map d b) := by
  dsimp only [atSimplex, tensorScheme]
  rw [Category.assoc, Copies.ι_map, X.map_comp, Category.assoc]

variable {W : HRR P (tensorScheme X K)} {R : RigidHypercover P (X.obj s)}

/-- Universal refinement over the nondegenerate pairs in a specified degree. -/
def IsTensorRow (R : RigidHypercover P (X.obj s)) (W : HRR P (tensorScheme X K)) : Prop :=
  R.IsFamilyOver (Y := fun x : TensorCell s K => (tensorScheme X K).obj x.target)
    (fun x => W.row x.target) (fun x => atSimplex X K x.arrow x.label)

theorem exists_tensorRow [LocallyNoetherianLevels X] [K.Finite]
    (W : HRR P (tensorScheme X K)) (s : SimplexCategoryᵒᵖ) :
    ∃ R : RigidHypercover P (X.obj s), IsTensorRow R W := by
  have := LocallyNoetherianLevels.level (X := X) s
  exact RigidDiagram.exists_family_over
    (Y := fun x : TensorCell s K => (tensorScheme X K).obj x.target)
    (fun x => W.row x.target) (fun x => W.pointed x.target)
    (fun x => atSimplex X K x.arrow x.label)

/-- Project also to a possibly degenerate pair. -/
theorem IsTensorRow.project (h : IsTensorRow R W) (a : s ⟶ t) (b : K.obj t) :
    Nonempty (R.Hom (W.row t) (atSimplex X K a b)) := by
  obtain ⟨x, d, rfl, rfl⟩ := TensorCell.exists_factor a b
  obtain ⟨φ⟩ := RigidDiagram.IsFamilyOver.proj h x
  exact ⟨(φ.comp (W.map d)).changeBase (atSimplex_map X K x.arrow x.label d)⟩

/-- The row maps of the right adjoint are forced by the universal refinements. -/
theorem IsTensorRow.operator [LocallyNoetherianLevels X] {T : RigidHypercover P (X.obj t)}
    (h : IsTensorRow R W) (h' : IsTensorRow T W) (a : s ⟶ t) :
    Nonempty (R.Hom T (X.map a)) := by
  have := LocallyNoetherianLevels.level (X := X) s
  refine RigidDiagram.IsFamilyOver.lift h' R (RigidDiagram.IsFamilyOver.pointed h) (X.map a)
    (fun x => ?_)
  obtain ⟨φ⟩ := h.project (a ≫ x.arrow) x.label
  exact ⟨φ.changeBase (atSimplex_comp X K a x.arrow x.label)⟩

end HRR

end EtaleHomotopy
