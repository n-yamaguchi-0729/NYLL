/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.NaturalTransformation
public import Nyll.EtaleHomotopy.Pro.Detection
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Pro-simplicial sets

We keep the cofiltered diagram of entire simplicial sets, as in
Friedlander, *Étale Homotopy of Simplicial Schemes*, §4. The functor
to simplicial objects of pro-sets is given by degreewise evaluation.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy

/-- Pro-simplicial sets with the index category in the universe of
simplicial sets. The constructions below also work with arbitrary index
universes using `Pro.{w, t} SSet.{u}`. -/
abbrev ProSSet := Pro.{u + 1, u + 1} SSet.{u}

namespace ProSSet

/-- Pro-set of simplices in dimension `n`. -/
def degree (n : ℕ) : Pro.{w, t} SSet.{u} ⥤ Pro.{w, t} (Type u) :=
  Pro.map (SSet.evaluation.obj (op ⦋n⦌))

/-- The degreewise evaluation functors constitute a simplicial pro-set. -/
def toSimplicialProSet :
    Pro.{w, t} SSet.{u} ⥤ SimplicialObject (Pro.{w, t} (Type u)) :=
  (SSet.evaluation ⋙ Pro.mapFunctor SSet (Type u)).flip

/-- The simplicial pro-set in degree `n` recovers the pro-set of `n`-simplices. -/
theorem toSimplicialProSet_obj_obj (X : Pro.{w, t} SSet.{u}) (n : ℕ) :
    (toSimplicialProSet.obj X).obj (op ⦋n⦌) = (degree n).obj X := rfl

/-- Taking connected components stage by stage, as in Friedlander,
Definition 5.1. -/
def π₀ : Pro.{w, t} SSet.{u} ⥤ Pro.{w, t} (Type u) :=
  Pro.map SSet.π₀Functor

/-- The vertices of a pro-simplicial set map to its connected components. -/
def toπ₀ : degree.{w, t, u} 0 ⟶ π₀ :=
  Pro.mapNatTrans SSet.toπ₀NatTrans

/-- The components at a specified stage of the diagram. -/
theorem π₀_obj_obj (X : Pro.{w, t} SSet.{u}) (i : X.I) :
    (π₀.obj X).diagram.obj i = (X.diagram.obj i).π₀ := rfl

/-- A comparison from the pro-set of components to a fixed set is an
isomorphism exactly when it induces the stated bijections of functions
into test sets. This is the pro-categorical criterion of Friedlander,
Proposition 5.2. -/
theorem isIso_π₀_toConst_iff (X : Pro.{w, t} SSet.{u}) (S : Type u)
    (f : π₀.obj X ⟶ (Pro.const _).obj S) :
    IsIso f ↔ ∀ T : Type u,
      Function.Bijective (fun g : S → T ↦ f ≫ (Pro.const _).map (TypeCat.ofHom g)) := by
  rw [Pro.isIso_toConst_iff]
  refine forall_congr' fun T ↦ ?_
  exact (Function.Bijective.of_comp_iff _
    (show Function.Bijective (TypeCat.ofHom : (S → T) → (S ⟶ T)) from
      ⟨fun _ _ h ↦ congrArg (fun p : S ⟶ T ↦ (p : S → T)) h, fun g ↦ ⟨g, rfl⟩⟩)).symm

end ProSSet

end EtaleHomotopy
