/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Skeleton
public import Nyll.EtaleHomotopy.Whitehead.RelativeSkeleton

/-!
# Whitehead lifting on every finite relative skeleton

For a prescribed final stage choose a refinement solving the disk
problem in the highest dimension. Inductively solve all lower dimensions
at this intermediate stage and attach the last cells simultaneously.
The relative homotopy is carried through each transition.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}

theorem Refinement.Lifts.step {r s b : Stage f} {p : Refinement b s} {q : Refinement s r}
    {n : ℕ} (e : p.Lifts n)
    (h : CellLift.CanLift n s.inclusion r.inclusion q.source q.target) :
    (p.comp q).Lifts (n + 1) := by
  obtain ⟨a, v, ha, hv, H⟩ := e
  obtain ⟨c, d, hc, hd, K⟩ := h.step q.realize b.inc.right a v hv
  refine ⟨c, d, ?_, hd, ?_⟩
  · rw [← intoSkeleton_next, SSet.toTop.map_comp, Category.assoc, hc, ← Category.assoc, ha,
      Refinement.comp_source]
  · rw [Refinement.comp_target]
    exact K.trans (H.comp_continuousMap q.target.hom)

/-- The index may depend on the dimension, but works for the entire skeleton. -/
theorem exists_skeleton_lift (r : Stage f) (h : ProHoPointedSSet.HomotopyGroupEquivalence f)
    (n : ℕ) : ∃ (s : Stage f) (d : Refinement s r), d.Lifts n := by
  induction n generalizing r with
  | zero =>
    obtain ⟨d, _⟩ := (r.restrictSquare (𝟙 _)).realize
    exact ⟨_, d, d.lifts_zero⟩
  | succ n ih =>
    obtain ⟨s, q, hq⟩ := r.exists_cell_lift h n
    obtain ⟨b, p, hp⟩ := ih s
    exact ⟨b, p.comp q, hp.step hq⟩

end EtaleHomotopy.Whitehead.Stage
