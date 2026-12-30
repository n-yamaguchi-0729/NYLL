/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Mixed
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Transport
public import Nyll.EtaleHomotopy.Whitehead.Exchange.Edges

/-!
# The initial path of a mixed filler

The mixed filler omitting the zeroth face retains the last face of
the first simplex. Its initial edge therefore gives exactly the path
used in the local coefficient transport at the zeroth face.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular (S edge₀₁)

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

private theorem edge_last (k : ℕ) :
    edge₀₁ k ≫ δ (Fin.last (k + 3)) = edge₀₁ (k + 1) := by
  apply Hom.ext_one_left
  · change (Fin.last (k + 3)).succAbove 0 = 0
    rw [Fin.succAbove_last, Fin.castSucc_zero]
  · change (Fin.last (k + 3)).succAbove 1 = 1
    rw [Fin.succAbove_last]
    rfl

private theorem edge_eq_of_last {X : SSet.{u}} {u v : X _⦋k + 3⦌}
    (h : X.δ (Fin.last (k + 3)) u = X.δ (Fin.last (k + 3)) v) :
    X.map (edge₀₁ (k + 1)).op u = X.map (edge₀₁ (k + 1)).op v := by
  rw [← edge_last, op_comp, X.map_comp]
  exact congrArg (X.map (edge₀₁ k).op) h

/-- The initial path is unchanged on passing to the first mixed filler. -/
theorem mixed_initialPath (e : SameIntersections x y) (t : I) :
    initialPath x t = TopCat.toSSetObj₁Equiv ((S Z).map (edge₀₁ (k + 1)).op (mixed e 0))
      (TopCat.I.homeomorph.symm t) := by
  let q := (includeSingular k Z).app _ (mixed e 0)
  have h : (layer k Z).δ (Fin.last (k + 3)) q = (layer k Z).δ (Fin.last (k + 3)) x := by
    unfold q
    rw [← SSet.δ_naturality_apply, mixed_gt e 0 _ (by
      change 0 < Fin.last (k + 3)
      exact Fin.castSucc_lt_last (0 : Fin (k + 3))), include_actual]
  have he := edge_eq_of_last h
  refine Eq.trans ?_ (initialPath_unit k (mixed e 0) t)
  let F (a : layer k Z _⦋1⦌) := TopCat.toSSetObj₁Equiv
    ((recoverSingular k Z).app (op ⟨⦋1⦌, by decide⟩) a) (TopCat.I.homeomorph.symm t)
  exact congrArg F he.symm

end EtaleHomotopy.Whitehead.Obstruction
