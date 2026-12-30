/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.GraphCriterion
public import Nyll.EtaleHomotopy.Whitehead.TruncatedDiagonal

/-!
# The pro-Whitehead theorem for homotopy groups

A diagonal into the coskeleton solves both tests by truncated objects.
In the connected pointed setting, isomorphisms on all positive homotopy
pro-groups are therefore equivalent to weak equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy

namespace Whitehead.Stage

open PointedSSet HomotopyCategory

variable {n : ℕ} {T : HomotopyCategory.{u}}

private def prolong {X : HomotopyCategory.{u}} (x : X ⟶ (coskeleton n).obj T) :
    (coskeleton n).obj X ⟶ (coskeleton n).obj T :=
  (coskeleton n).map x ≫ inv ((toCoskeleton n).app ((coskeleton n).obj T))

private theorem toCoskeleton_prolong {X : HomotopyCategory.{u}}
    (x : X ⟶ (coskeleton n).obj T) : (toCoskeleton n).app X ≫ prolong x = x := by
  rw [prolong, ← Category.assoc, ← (toCoskeleton n).naturality, Functor.id_map,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem prolong_eq {X Y : HomotopyCategory.{u}} (i : X ⟶ Y)
    {x y : Y ⟶ (coskeleton n).obj T} (e : i ≫ x = i ≫ y) :
    (coskeleton n).map i ≫ prolong x = (coskeleton n).map i ≫ prolong y := by
  rw [prolong, prolong, ← Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
    Category.assoc]

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} {r : Stage f}

theorem TruncatedDiagonal.extends (h : r.TruncatedDiagonal n) :
    r.Extends ((coskeleton n).obj T) := by
  intro x
  obtain ⟨s, d, m, hm, _⟩ := h
  refine ⟨s, d, m ≫ prolong x, ?_⟩
  rw [← Category.assoc, hm, Category.assoc, toCoskeleton_prolong]

theorem TruncatedDiagonal.separates (h : r.TruncatedDiagonal n) :
    r.Separates ((coskeleton n).obj T) := by
  intro x y e
  obtain ⟨s, d, m, _, hm⟩ := h
  refine ⟨s, d, ?_⟩
  have he := congrArg (fun z ↦ m ≫ z) (prolong_eq _ e)
  rw [← Category.assoc, ← Category.assoc, hm, Category.assoc, Category.assoc,
    toCoskeleton_prolong, toCoskeleton_prolong] at he
  exact he

end Whitehead.Stage

namespace ProHoPointedSSet

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} (f : P ⟶ Q)

/-- Theorem 6.2, (b) implies (a), for connected pointed pro-homotopy types. -/
theorem weakEquivalence_of_homotopyGroupEquivalence (h : HomotopyGroupEquivalence f) :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) :=
  Whitehead.Stage.weakEquivalence_of_tests f
    (fun r _ k ↦ (r.truncatedDiagonal h (k + 1)).extends)
    (fun r _ k ↦ (r.truncatedDiagonal h (k + 1)).separates)

/-- The homotopy group criterion for a weak equivalence. -/
theorem weakEquivalence_iff_homotopyGroupEquivalence :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) ↔ HomotopyGroupEquivalence f :=
  ⟨homotopyGroupEquivalence_of_weakEquivalence f, weakEquivalence_of_homotopyGroupEquivalence f⟩

end ProHoPointedSSet

end EtaleHomotopy
