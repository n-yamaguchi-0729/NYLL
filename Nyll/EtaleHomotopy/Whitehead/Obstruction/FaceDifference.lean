/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Transport
public import Nyll.EtaleHomotopy.Whitehead.Exchange.Difference

/-!
# The difference of two retained faces

We compare faces having the same boundary in the coefficient group over
the first face. Both singular representatives have the indicated basepoint.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

variable {k : ℕ} {Z : TopCat.{u}}

theorem vertex_actual (x : layer k Z _⦋k + 2⦌) : Singular.vertex (actual x) = vertex x :=
  (vertex_unit k (actual x)).symm.trans (congrArg vertex (include_actual x))

variable {x y : layer k Z _⦋k + 2⦌}

theorem SameBoundary.vertex_eq (h : SameBoundary x y) : vertex x = vertex y :=
  (vertex_actual x).symm.trans (h.matching.vertex_eq.trans (vertex_actual y))

theorem SameBoundary.symm (h : SameBoundary x y) : SameBoundary y x :=
  fun j ↦ (h j).symm

/-- The difference of retained faces in the fiber at the first one. -/
def faceDifference (h : SameBoundary x y) : (coefficients k Z).fiber x :=
  Singular.difference (actual x) (actual y) h.matching (vertex x)
    (vertex_actual x) (h.matching.vertex_eq.symm.trans (vertex_actual x))

theorem faceDifference_refl (x : layer k Z _⦋k + 2⦌) :
    faceDifference (x := x) (y := x) (fun _ ↦ rfl) = 0 :=
  Singular.difference_refl (actual x) (vertex x) (vertex_actual x)

end EtaleHomotopy.Whitehead.Obstruction
