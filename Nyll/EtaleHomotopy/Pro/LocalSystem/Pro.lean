/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Basic
public import Nyll.EtaleHomotopy.Pro.Extension.Functor
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Local systems on pro-simplicial sets

A local system on a pro-simplicial set is represented by a local system
at one stage, with two representatives identified when they become
isomorphic on a common refinement. This definition, from Friedlander,
*Étale Homotopy of Simplicial Schemes*, p. 48, is contravariantly
functorial via continuous extension.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

/-- The class of an individual local coefficient system. -/
def LocalSystem.isoClass {A : Type s} [Category.{v} A] {X : SSet.{u}}
    (L : LocalSystem X A) : (localSystemClasses A).obj (op X) :=
  Quotient.mk (isIsomorphicSetoid (LocalSystem X A)) L

namespace ProSSet

/-- Local systems up to isomorphism after common refinement. -/
noncomputable def systems (A : Type s) [Category.{v} A] :
    (Pro.{w, t} SSet.{u})ᵒᵖ ⥤ Type (max w u v s) :=
  Pro.extend (localSystemClasses A ⋙ uliftFunctor.{w})

variable {A : Type s} [Category.{v} A] (X : Pro.{w, t} SSet.{u})

/-- The pro-local system represented by a coefficient system at stage `i`. -/
noncomputable def systemAt (i : X.I) (L : LocalSystem (X.diagram.obj i) A) :
    (systems A).obj (op X) :=
  Pro.extendι (localSystemClasses A ⋙ uliftFunctor.{w}) X i (ULift.up L.isoClass)

/-- A local system on a pro-simplicial set always comes from one stage. -/
theorem exists_systemAt (x : (systems A).obj (op X)) :
    ∃ i L, systemAt X i L = x := by
  let D := X.diagram.op ⋙ localSystemClasses A ⋙ uliftFunctor.{w}
  obtain ⟨j, y, h⟩ := Types.jointly_surjective D (colimit.isColimit _) x
  obtain ⟨L, e⟩ := Quotient.exists_rep
    (s := isIsomorphicSetoid (LocalSystem (X.diagram.obj j.unop) A)) y.down
  exact ⟨j.unop, L, (congrArg (fun z ↦ colimit.ι D j (ULift.up z)) e).trans h⟩

/-- Two local systems represent the same class exactly when there is a
common refinement on which their pullbacks are isomorphic. -/
theorem systemAt_eq_iff {i j : X.I} (L : LocalSystem (X.diagram.obj i) A)
    (M : LocalSystem (X.diagram.obj j) A) :
    systemAt X i L = systemAt X j M ↔
      ∃ (k : X.I) (a : k ⟶ i) (b : k ⟶ j),
        Nonempty (L.pullback (X.diagram.map a) ≅ M.pullback (X.diagram.map b)) := by
  refine (Types.FilteredColimit.colimit_eq_iff
    (X.diagram.op ⋙ localSystemClasses A ⋙ uliftFunctor.{w})
    (i := op i) (j := op j) (xi := ULift.up L.isoClass) (xj := ULift.up M.isoClass)).trans ?_
  constructor
  · rintro ⟨k, a, b, h⟩
    refine ⟨k.unop, a.unop, b.unop, ?_⟩
    exact Quotient.exact (s := isIsomorphicSetoid (LocalSystem (X.diagram.obj k.unop) A))
      (a := L.pullback (X.diagram.map a.unop)) (b := M.pullback (X.diagram.map b.unop))
      (congrArg ULift.down h)
  · rintro ⟨k, a, b, h⟩
    refine ⟨op k, a.op, b.op, congrArg ULift.up ?_⟩
    exact Quotient.sound (s := isIsomorphicSetoid (LocalSystem (X.diagram.obj k) A)) h

/-- Pullback along a strict map uses its specified stage map. -/
theorem systems_map_strict {Y : Pro.{w, t} SSet.{u}} (a : Y.I ⥤ X.I)
    (φ : a ⋙ X.diagram ⟶ Y.diagram) (j : Y.I) (L : LocalSystem (Y.diagram.obj j) A) :
    (systems A).map (Pro.strict a φ : X ⟶ Y).op (systemAt Y j L) =
      systemAt X (a.obj j) (L.pullback (φ.app j)) :=
  congrArg (fun f : ULift.{w} ((localSystemClasses A).obj (op (Y.diagram.obj j))) ⟶
      (systems A).obj (op X) ↦ f (ULift.up L.isoClass))
    (Pro.extendι_strict (localSystemClasses A ⋙ uliftFunctor.{w}) a φ j)

end ProSSet

end EtaleHomotopy
