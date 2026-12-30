/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Equivalence
public import Nyll.EtaleHomotopy.Pro.Simplicial.Components
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Local systems on a connected pointed simplicial set

On choosing a base vertex, monodromy of a connected simplicial set is
equivalently an action of its fundamental group. This is the categorical
form of the classification in Friedlander, *Étale Homotopy of Simplicial
Schemes*, p. 48.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy

variable {X Y Z : SSet.{u}}

open SSet.FundamentalGroupoid

/-- The fundamental group of a simplicial set based at a vertex. -/
abbrev fundamentalGroup (x : X _⦋0⦌) :=
  Aut (SSet.FundamentalGroupoid.mk x)

/-- Vertices in the same component are isomorphic in the fundamental groupoid. -/
theorem nonempty_iso_of_π₀_eq {x y : X _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Nonempty (SSet.FundamentalGroupoid.mk x ≅ SSet.FundamentalGroupoid.mk y) := by
  replace h := (SSet.π₀.mk_eq_mk_iff x y).mp h
  induction h with
  | rel x y e =>
    obtain ⟨e⟩ := e
    exact ⟨(Groupoid.isoEquivHom _ _).symm (homMk e)⟩
  | refl x => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

/-- Inclusion of the one-object groupoid of the fundamental group. -/
def includeBaseVertex (x : X _⦋0⦌) : SingleObj (fundamentalGroup x) ⥤ X.FundamentalGroupoid :=
  SingleObj.functor Aut.toEnd

/-- The full subgroupoid on the chosen vertex is a one-object groupoid. -/
def fullyFaithfulIncludeBaseVertex (x : X _⦋0⦌) : (includeBaseVertex x).FullyFaithful where
  preimage f := Aut.of ((Groupoid.isoEquivHom _ _).symm f)
  map_preimage _ := rfl
  preimage_map _ := Aut.ext (Iso.ext rfl)

instance [X.IsPreconnected] (x : X _⦋0⦌) : (includeBaseVertex x).IsEquivalence where
  faithful := (fullyFaithfulIncludeBaseVertex x).faithful
  full := (fullyFaithfulIncludeBaseVertex x).full
  essSurj := ⟨fun y ↦ by
    obtain ⟨z, rfl⟩ := mk_surjective y
    exact ⟨SingleObj.star _, nonempty_iso_of_π₀_eq
      (Subsingleton.elim (SSet.π₀.mk x) (SSet.π₀.mk z))⟩⟩

/-- On a pointed connected simplicial set, local systems are equivalent
to actions of its fundamental group in the coefficient category. -/
noncomputable def localSystemsEquivActions [X.IsPreconnected] (x : X _⦋0⦌)
    (A : Type s) [Category.{v} A] : LocalSystem X A ≌ Action A (fundamentalGroup x) :=
  LocalSystem.monodromyEquivalence X A |>.trans
    ((includeBaseVertex x).asEquivalence.symm.congrLeft.trans
      (Action.functorCategoryEquivalence A (fundamentalGroup x)).symm)

/-- The underlying object of the action is the fiber at the chosen vertex. -/
theorem localSystemsEquivActions_obj [X.IsPreconnected] (x : X _⦋0⦌)
    {A : Type s} [Category.{v} A] (L : LocalSystem X A) :
    ((localSystemsEquivActions x A).functor.obj L).V = L.fiber x := rfl

end EtaleHomotopy
