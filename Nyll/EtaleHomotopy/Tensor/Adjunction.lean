/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Row
public import Mathlib.CategoryTheory.Limits.Final

/-!
# The right adjoint to tensoring rigid hypercovers

The construction for a finite simplicial set K uses all nondegenerate
pairs, so it needs neither purity of dimension nor nonsingularity of K.
For K a standard simplex this gives the adjoint used by Friedlander in
Proposition 4.7.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X : SimplicialObject Scheme.{u}} {K : SSet.{u}}
  {W : HRR P (tensorScheme X K)} {R : HRR P X}

/-- The universal rows of the right adjoint, assembled into a rigid hypercover. -/
def IsTensorRight (R : HRR P X) (W : HRR P (tensorScheme X K)) : Prop :=
  ∀ s, IsTensorRow (R.row s) W

variable [LocallyNoetherianLevels X]

theorem exists_tensorRight [K.Finite] (W : HRR P (tensorScheme X K)) :
    ∃ R : HRR P X, R.IsTensorRight W := by
  choose A h using exists_tensorRow W
  exact ⟨{ row := A
           map := fun {s t} a => Classical.choice ((h s).operator (h t) a)
           pointed := fun s => RigidDiagram.IsFamilyOver.pointed (h s) }, h⟩

/-- Restrict the universal projections to identity operators and glue the resulting
maps on the labelled copies. -/
def IsTensorRight.counit (h : R.IsTensorRight W) : R.tensor K ⟶ W :=
  (tensorHomEquiv R W).symm fun s b =>
    (Classical.choice ((h s).project (𝟙 s) b)).changeBase (atSimplex_id X K b)

/-- A map of tensors gives a cone over all labelled operators, hence a map
into the universal object. -/
def IsTensorRight.lift (h : R.IsTensorRight W) (U : HRR P X) (i : U.tensor K ⟶ W) :
    U ⟶ R := by
  refine ⟨fun s => ?_⟩
  have := LocallyNoetherianLevels.level (X := X) s
  refine Classical.choice (RigidDiagram.IsFamilyOver.lift (h s) (U.row s) (U.pointed s) (𝟙 _)
    fun x => ?_)
  exact ⟨((U.map x.arrow).comp (tensorHomEquiv U W i x.target x.label)).changeBase
    (Category.id_comp _).symm⟩

variable (P X K) [K.Finite]

/-- The functor obtained by simultaneous rigid pullbacks in every degree. -/
def tensorRight : HRR P (tensorScheme X K) ⥤ HRR P X where
  obj W := (exists_tensorRight W).choose
  map {V W} i := (exists_tensorRight W).choose_spec.lift _
    ((exists_tensorRight V).choose_spec.counit ≫ i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Finite tensoring admits a right adjoint at the level of rigid indices. -/
def tensorAdjunction : tensorIndex P X K ⊣ tensorRight P X K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U W =>
        { toFun := (exists_tensorRight W).choose_spec.lift U
          invFun := fun i => (tensorIndex P X K).map i ≫
            (exists_tensorRight W).choose_spec.counit
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (tensorIndex P X K).IsLeftAdjoint := ⟨_, ⟨tensorAdjunction P X K⟩⟩

end HRR

end EtaleHomotopy
