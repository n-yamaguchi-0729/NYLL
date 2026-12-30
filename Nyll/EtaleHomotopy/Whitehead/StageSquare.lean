/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Stage

/-!
# Refinement of representatives of a pro-map

The right transition may be prescribed. On the left one may require
factorization through any specified transition to the initial stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} (s r : Stage f)

/-- Refinement before selecting concrete maps of based spaces. -/
structure Square where
  /-- The source transition. -/
  left : s.i ⟶ r.i
  /-- The target transition. -/
  right : s.j ⟶ r.j
  /-- A square in the connected pointed homotopy category. -/
  comm : s.a ≫ Q.diagram.map right = P.diagram.map left ≫ r.a

/-- A representative at the same target after refining only the source. -/
def restrict {k : P.I} (l : k ⟶ r.i) : Stage f where
  i := k
  j := r.j
  a := P.diagram.map l ≫ r.a
  rep := (P.stage_refine l r.a).trans r.rep

/-- The canonical square from a source refinement. -/
def restrictSquare {k : P.I} (l : k ⟶ r.i) : Square (r.restrict l) r :=
  ⟨l, 𝟙 _, by
    change (P.diagram.map l ≫ r.a) ≫ Q.diagram.map (𝟙 r.j) = _
    rw [Q.diagram.map_id, Category.comp_id]
    rfl⟩

/-- Choose a refinement over a specified stage of the target, requiring the
source transition to factor through a prescribed map. -/
theorem exists_refinement {k : P.I} {l : Q.I} (u : k ⟶ r.i) (v : l ⟶ r.j) :
    ∃ (i : P.I) (a : P.diagram.obj i ⟶ Q.diagram.obj l) (p : i ⟶ k),
      P.stage i a = f.app l ∧ a ≫ Q.diagram.map v = P.diagram.map (p ≫ u) ≫ r.a := by
  obtain ⟨b, h, e⟩ := f.exists_stage l
  have he : P.stage b (h ≫ Q.diagram.map v) = P.stage k (P.diagram.map u ≫ r.a) := by
    rw [← Pro.post_stage, e, f.naturality, P.stage_refine, r.rep]
  obtain ⟨i, t, p, hp⟩ := (P.stage_eq_iff).mp he
  refine ⟨i, P.diagram.map t ≫ h, p, (P.stage_refine t h).trans e, ?_⟩
  rw [Category.assoc, hp, Functor.map_comp, Category.assoc]

variable {s r}
namespace Square

/-- A refinement can be followed by another one. -/
def comp {b : Stage f} (p : Square b s) (q : Square s r) : Square b r where
  left := p.left ≫ q.left
  right := p.right ≫ q.right
  comm := by
    rw [Functor.map_comp, ← Category.assoc, p.comm, Category.assoc, q.comm,
      Functor.map_comp, Category.assoc]

end Square

end EtaleHomotopy.Whitehead.Stage
