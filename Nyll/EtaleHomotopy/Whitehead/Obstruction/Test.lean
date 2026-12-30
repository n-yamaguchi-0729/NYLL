/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyAbsolute
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderFaces

/-!
# The two relative extension problems

Use the graph to extend a class and the cylinder with its wall and
ends to prove uniqueness. Both problems admit the same induction on
the coskeleton degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead

open RelativeCylinder

/-- The pair on which the extension problem is posed. -/
inductive Test
  /-- Extend a map given on the source. -/
  | graph
  /-- Extend a homotopy given on the wall and on the two ends. -/
  | cylinder

namespace Test

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} (k : Test) (r : Stage f)

/-- The subspace on which values are prescribed. -/
def sub : SSet.{u} :=
  match k with
  | graph => r.X.right
  | cylinder => (side r.inc.right).toSSet

/-- The whole space. -/
def space : SSet.{u} :=
  match k with
  | graph => r.B.right
  | cylinder => r.B.right ⊗ Δ[1]

/-- Inclusion of the subspace. -/
def inclusion : k.sub r ⟶ k.space r := by
  cases k with
  | graph => exact r.inc.right
  | cylinder => exact (side r.inc.right).ι

instance : Mono (k.inclusion r) := by
  cases k with
  | graph => exact inferInstanceAs (Mono r.inc.right)
  | cylinder => exact inferInstanceAs (Mono (side r.inc.right).ι)

variable {r} {s b : Stage f} (d : s.Refinement r)

/-- Transition on the prescribed subspace. -/
def left : k.sub s ⟶ k.sub r := by
  cases k with
  | graph => exact d.src.right
  | cylinder => exact mapSide d.incSquare

/-- Transition on the whole space. -/
def right : k.space s ⟶ k.space r := by
  cases k with
  | graph => exact d.tgt.right
  | cylinder => exact d.tgt.right ▷ Δ[1]

theorem square : CommSq (k.left d) (k.inclusion s) (k.inclusion r) (k.right d) := by
  cases k with
  | graph => exact d.incSquare
  | cylinder => exact sideSquare d.incSquare

@[reassoc]
theorem right_comp (p : b.Refinement s) :
    k.right (p.comp d) = k.right p ≫ k.right d := by
  cases k with
  | graph => rfl
  | cylinder => exact comp_whiskerRight p.tgt.right d.tgt.right Δ[1]

@[reassoc]
theorem left_comp (p : b.Refinement s) :
    k.left (p.comp d) = k.left p ≫ k.left d := by
  apply (cancel_mono (k.inclusion r)).mp
  rw [(k.square _).w, k.right_comp, Category.assoc, (k.square _).w,
    (k.square p).w_assoc]

/-- The supplied map extends after one strict refinement. -/
def Solvable {K : SSet.{u}} (a : k.sub r ⟶ K) : Prop :=
  ∃ (s : Stage f) (d : s.Refinement r) (b : k.space s ⟶ K),
    k.inclusion s ≫ b = k.left d ≫ a

theorem Solvable.of_refinement {K : SSet.{u}} (a : k.sub r ⟶ K)
    (h : k.Solvable (k.left d ≫ a)) : k.Solvable a := by
  obtain ⟨b, p, g, e⟩ := h
  refine ⟨b, p.comp d, g, ?_⟩
  rw [e, k.left_comp, Category.assoc]

end Test

end EtaleHomotopy.Whitehead
