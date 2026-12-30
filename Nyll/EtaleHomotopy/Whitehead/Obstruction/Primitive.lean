/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyPrimitive
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Test

/-!
# A common vanishing statement for the two test pairs

On both the graph and the cylinder we may prescribe a zero restriction
of the primitive. The degree of the cocycle is at least three for the
obstructions used below.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Test

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {k : ℕ} (p : Test) (r : Stage f)

theorem exists_primitive (h : ProHoPointedSSet.CohomologicalEquivalence f)
    (L : LocalSystem (p.space r) Ab.{u}) (z : L.normalizedCocycles (k + 3))
    (hz : (L.restrictNormalized (p.inclusion r)).f (k + 3) z.val = 0) :
    ∃ (s : Stage f) (d : s.Refinement r)
      (v : (L.pullback (p.right d)).normalizedCochains.X (k + 2)),
      ((L.pullback (p.right d)).restrictNormalized (p.inclusion s)).f (k + 2) v = 0 ∧
      (L.pullback (p.right d)).normalizedCochains.d (k + 2) (k + 3) v =
        (L.restrictNormalized (p.right d)).f (k + 3) z.val := by
  cases p with
  | graph => exact r.exists_relative_primitive h L z hz
  | cylinder => exact r.exists_cylinder_primitive h L z hz

theorem solvable_of_extension {K : SSet.{u}} (a : p.sub r ⟶ K)
    (b : p.space r ⟶ K) (e : p.inclusion r ≫ b = a) : p.Solvable a := by
  obtain ⟨d, _⟩ := (r.restrictSquare (𝟙 _)).realize
  refine ⟨_, d, p.right d ≫ b, ?_⟩
  rw [← Category.assoc, ← (p.square d).w, Category.assoc, e]

end EtaleHomotopy.Whitehead.Test
