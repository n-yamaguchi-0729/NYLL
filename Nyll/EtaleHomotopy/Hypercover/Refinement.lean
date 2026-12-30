/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Index

/-!
# Common refinements, base change and cofilteredness

The rowwise universal property supplies the horizontal operators, including
all degeneracies. Rigidity then yields their simplicial relations. This is the
construction behind Friedlander, Proposition 4.3, with the compatibility of the
chosen degeneracies displayed in the index category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X Z : SimplicialObject Scheme.{u}}
  {J : Type v} {Y : J → SimplicialObject Scheme.{u}} {B : ∀ j, HRR P (Y j)}
  {f : ∀ j, X ⟶ Y j} {U : HRR P X}

/-- A universal family in every base degree. -/
def IsFamilyOver (U : HRR P X) (B : ∀ j, HRR P (Y j)) (f : ∀ j, X ⟶ Y j) : Prop :=
  ∀ s, (U.row s).IsFamilyOver (fun j => (B j).row s) (fun j => (f j).app s)

/-- Each projection is a morphism of simplicial rigid hypercovers. -/
def IsFamilyOver.proj (h : U.IsFamilyOver B f) (j : J) : U.OverHom (B j) (f j) where
  app s := Classical.choice ((h s).proj j)

/-- An incoming cone factors over a prescribed morphism of the bases. -/
def IsFamilyOver.lift (h : U.IsFamilyOver B f) [LocallyNoetherianLevels Z] (V : HRR P Z)
    (e : Z ⟶ X) (φ : ∀ j, V.OverHom (B j) (e ≫ f j)) : V.OverHom U e where
  app s := by
    have := LocallyNoetherianLevels.level (X := Z) s
    exact Classical.choice <| (h s).lift (V.row s) (V.pointed s) (e.app s)
      (fun j => ⟨(φ j).app s⟩)

/-- Projection after the universal lift. -/
theorem IsFamilyOver.lift_proj (h : U.IsFamilyOver B f) [LocallyNoetherianLevels Z]
    (V : HRR P Z) (e : Z ⟶ X) (φ : ∀ j, V.OverHom (B j) (e ≫ f j)) (j : J) :
    (h.lift V e φ).comp (h.proj j) = φ j := Subsingleton.elim _ _

private theorem exists_horizontal [LocallyNoetherianLevels X]
    (R : ∀ s, RigidHypercover P (X.obj s))
    (h : ∀ s, (R s).IsFamilyOver (fun j => (B j).row s) (fun j => (f j).app s))
    {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) : Nonempty ((R s).Hom (R t) (X.map a)) := by
  have := LocallyNoetherianLevels.level (X := X) s
  refine (h t).lift (R s) (h s).pointed (X.map a) fun j => ?_
  obtain ⟨φ⟩ := (h s).proj j
  exact ⟨(φ.comp ((B j).map a)).changeBase ((f j).naturality a).symm⟩

/-- Universal simultaneous refinements over finitely many base maps. -/
theorem exists_family_over [Finite J] [LocallyNoetherianLevels X]
    (B : ∀ j, HRR P (Y j)) (f : ∀ j, X ⟶ Y j) :
    ∃ U : HRR P X, U.IsFamilyOver B f := by
  have aux (s : SimplexCategoryᵒᵖ) :
      ∃ V : RigidHypercover P (X.obj s),
        V.IsFamilyOver (fun j => (B j).row s) (fun j => (f j).app s) := by
    have := LocallyNoetherianLevels.level (X := X) s
    exact RigidDiagram.exists_family_over _ (fun j => (B j).pointed s) _
  choose R h using aux
  exact ⟨{ row := R
           map := fun a => Classical.choice (exists_horizontal (B := B) (f := f) R h a)
           pointed := fun s => (h s).pointed }, h⟩

variable (P X) [LocallyNoetherianLevels X]

/-- The universal empty family gives an object for every base. -/
theorem nonempty : Nonempty (HRR P X) := by
  obtain ⟨U, _⟩ := exists_family_over (X := X) (P := P) (Y := fun _ : Empty => X)
    (fun j => nomatch j) (fun _ => 𝟙 X)
  exact ⟨U⟩

variable {P X}

/-- Any two rigid hypercovers have a common refinement. -/
theorem exists_refinement (U V : HRR P X) : ∃ W : HRR P X, Nonempty (W ⟶ U) ∧ Nonempty (W ⟶ V) := by
  let A : Bool → HRR P X := fun b => if b then U else V
  obtain ⟨W, h⟩ := exists_family_over (Y := fun _ : Bool => X) A (fun _ => 𝟙 X)
  exact ⟨W, ⟨h.proj true⟩, ⟨h.proj false⟩⟩

/-- The category indexing the étale topological type is cofiltered. -/
instance : IsCofiltered (HRR P X) where
  nonempty := nonempty P X
  cone_objs U V := by
    obtain ⟨W, ⟨a⟩, ⟨b⟩⟩ := exists_refinement U V
    exact ⟨W, a, b, trivial⟩
  cone_maps U _ _ _ := ⟨U, 𝟙 _, Subsingleton.elim _ _⟩

end HRR

end EtaleHomotopy
