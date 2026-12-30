/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.HomCover
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Embedding a local system into products of a fixed object

Fix an object `M`. To each fiber `B` associate a copy of `M` for
each morphism `B ⟶ M`. Evaluation gives a natural map to their product.
If `M` is the product of all fibers, evaluation is a split monomorphism
on each simplex. The splitting need not be compatible with transport.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [HasProducts.{u} A]
  (L : LocalSystem X A) (M : A) {i j : SimplexCategory}

/-- The product of copies of `M` indexed by morphisms from the given object. -/
abbrev evaluationFunctor : A ⥤ A := (yoneda.obj M).rightOp ⋙ piConst.obj M

/-- A local system of functions on the fibers of the associated covering. -/
def functions : LocalSystem X A :=
  ⟨L.obj ⋙ evaluationFunctor M, fun {_ _} a ↦ by
    have := L.property a
    exact inferInstanceAs (IsIso ((evaluationFunctor M).map (L.obj.map a)))⟩

theorem functions_pullback (f : Y ⟶ X) :
    (L.functions M).pullback f = (L.pullback f).functions M := rfl

/-- Read off a coordinate of the product corresponding to a given label. -/
def coordinate {x : X.obj (op i)} (g : L.fiber x ⟶ M) :
    (L.functions M).fiber x ⟶ M := Pi.π (fun _ : L.fiber x ⟶ M ↦ M) g

@[reassoc]
theorem transport_coordinate (a : i ⟶ j) {x : X.obj (op i)} {y : X.obj (op j)}
    (h : X.map a.op y = x) (g : L.fiber y ⟶ M) :
    (L.functions M).transport a h ≫ L.coordinate M g =
      L.coordinate M (L.transport a h ≫ g) := by
  exact (Pi.map'_comp_π (f := fun _ : L.fiber x ⟶ M ↦ M)
    (g := fun _ : L.fiber y ⟶ M ↦ M) (fun t ↦ L.transport a h ≫ t) (fun _ ↦ 𝟙 M)
    g).trans (Category.comp_id _)

/-- Evaluation against all labels is natural in the simplex. -/
def evaluate : L ⟶ L.functions M :=
  ObjectProperty.homMk
    { app z := Pi.lift (fun g : L.obj.obj z ⟶ M ↦ g)
      naturality := by
        intro x y a
        refine Pi.hom_ext _ _ fun g ↦ ?_
        erw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.map'_comp_π,
          Category.comp_id, Pi.lift_comp_π]
        rfl }

@[reassoc]
theorem evaluate_coordinate {x : X.obj (op i)} (g : L.fiber x ⟶ M) :
    (L.evaluate M).hom.app (op (X.elementsMk _ x)) ≫ L.coordinate M g = g :=
  Pi.lift_comp_π id g

/-- A single target receiving all the fibers as retracts. -/
def allFibers : A := ∏ᶜ L.obj.obj

variable [HasZeroMorphisms A]

/-- The evaluation map has a retraction on each fiber. -/
def retractAt (z : X.Elementsᵒᵖ) :
    (L.functions L.allFibers).obj.obj z ⟶ L.obj.obj z := by
  classical
  let g : L.obj.obj z ⟶ L.allFibers :=
    Pi.lift (fun t ↦ if h : z = t then L.obj.map (eqToHom h) else 0)
  exact Pi.π (fun _ : L.obj.obj z ⟶ L.allFibers ↦ L.allFibers) g ≫ Pi.π L.obj.obj z

@[reassoc]
theorem evaluate_retractAt (z : X.Elementsᵒᵖ) :
    (L.evaluate L.allFibers).hom.app z ≫ L.retractAt z = 𝟙 _ := by
  classical
  unfold retractAt
  dsimp only
  erw [← Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
  rw [dite_eq_left rfl]
  exact L.obj.map_id z

theorem mono_evaluate_app (z : X.Elementsᵒᵖ) :
    Mono ((L.evaluate L.allFibers).hom.app z) :=
  mono_of_mono_fac (L.evaluate_retractAt z)

end EtaleHomotopy.LocalSystem
