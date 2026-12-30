/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Condition
public import Nyll.EtaleHomotopy.Whitehead.HomotopyGroups

/-!
# Relative lifting after refinement

For each disk dimension separately, choose a refinement which solves
all the relative lifting problems in that dimension at once. Two
successive refinements handle the kernel and the image conditions.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}

/-- One refinement works for all cells of the given dimension. -/
theorem exists_cell_lift (r : Stage f) (h : ProHoPointedSSet.HomotopyGroupEquivalence f)
    (n : ℕ) :
    ∃ (s : Stage f) (d : Refinement s r),
      CellLift.CanLift n s.inclusion r.inclusion d.source d.target := by
  cases n with
  | zero =>
    have : Nonempty |r.X.right| := ⟨Higher.point r.X⟩
    have := pathConnected_realization r.B
    obtain ⟨d, _⟩ := (r.restrictSquare (𝟙 _)).realize
    exact ⟨_, d, CellLift.canLift_zero _ _ _ _⟩
  | succ n =>
    obtain ⟨s, q, hi⟩ := r.exists_image h (n + 1)
    obtain ⟨b, p, hk⟩ := s.exists_kernel h n
    have := pathConnected_realization b.X
    have := pathConnected_realization s.X
    refine ⟨b, p.comp q, ?_⟩
    rw [Refinement.comp_source, Refinement.comp_target]
    exact CellLift.canLift_succ n _ _ _ _ _ _ _ p.realize q.realize (Higher.point b.X)
      (@hk) (hi (Higher.map_point p.src))

end EtaleHomotopy.Whitehead.Stage
