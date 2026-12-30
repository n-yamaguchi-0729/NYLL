/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SetClasses

/-!
# Refinement of the fixed-fiber classes

Refining a hypercover leaves a sheaf class unchanged and pulls a
coefficient system back along the map of component simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {S : Type u}

/-- A pullback of systems preserves the prescribed model of the fibers. -/
def setSystemPullback {K L : SSet.{u}} (g : K ⟶ L) (S : Type u) :
    setSystemClasses L S → setSystemClasses K S :=
  fun x ↦ ⟨(localSystemClasses (Type u)).map g.op x.val, by
    obtain ⟨x, M, h, rfl⟩ := x
    exact ⟨M.pullback g, fun i ↦ h (g.app (op ⦋0⦌) i), rfl⟩⟩

namespace SetSheaf

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V : SimplicialHypercover X} (f : V ⟶ U)

include f in
/-- A sheaf trivial on the vertex open is trivial there after refinement. -/
theorem classesAt_mono [(components.obj X).IsConnected] (S : Type u) :
    classesAt U S ⊆ classesAt V S := by
  intro x hx
  obtain ⟨a, ha⟩ := FrameAt.sheafClass_surjective U S ⟨x, hx⟩
  have h : (a.refine f).sheafClass.val = x := congrArg Subtype.val ha
  rw [← h]
  exact (a.refine f).sheafClass.property

theorem FrameAt.systemClass_refine (a : FrameAt U S) :
    (a.refine f).systemClass = setSystemPullback (components.map f.down.diagonal) S
      a.systemClass :=
  Subtype.ext (congrArg LocalSystem.isoClass (a.system_refine f))

end SetSheaf

end EtaleHomotopy
