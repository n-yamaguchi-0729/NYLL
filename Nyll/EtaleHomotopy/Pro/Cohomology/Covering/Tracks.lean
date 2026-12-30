/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

/-!
# Lifting edges and triangles in a cartesian covering

Transport can be used without choosing identifications of the fibers.
An edge downstairs tracks two vertices upstairs if it has a lift with
these endpoints. A lifted triangle gives the composition law.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

variable {A B : SSet.{u}} {p : A ⟶ B}

/-- An edge downstairs tracks the given pair of vertices upstairs. -/
def Tracks (p : A ⟶ B) (e : B _⦋1⦌) (x y : A _⦋0⦌) : Prop :=
  ∃ v : A _⦋1⦌, p.app _ v = e ∧ A.δ 1 v = x ∧ A.δ 0 v = y

variable {x y z : A _⦋0⦌} {e : B _⦋1⦌}

/-- Projection of the initial point of a lifted edge. -/
theorem Tracks.src (h : Tracks p e x y) : p.app _ x = B.δ 1 e := by
  obtain ⟨v, rfl, rfl, _⟩ := h
  exact SSet.δ_naturality_apply p _ _

/-- Projection of the final point of a lifted edge. -/
theorem Tracks.tgt (h : Tracks p e x y) : p.app _ y = B.δ 0 e := by
  obtain ⟨v, rfl, _, rfl⟩ := h
  exact SSet.δ_naturality_apply p _ _

/-- The degenerate edge fixes every vertex of its fiber. -/
theorem tracks_degenerate (p : A ⟶ B) (x : A _⦋0⦌) :
    Tracks p (B.σ 0 (p.app _ x)) x x :=
  ⟨A.σ 0 x, SSet.σ_naturality_apply p _ _, A.δ_comp_σ_succ_apply 0 x,
    A.δ_comp_σ_self_apply 0 x⟩

variable (hp : CartesianCover p)

include hp

/-- Lift an edge from its initial point. -/
theorem exists_track (h : p.app _ x = B.δ 1 e) : ∃ y, Tracks p e x y := by
  obtain ⟨v, hv, ev⟩ := hp.exists_lift (SimplexCategory.δ 1).op e x h
  exact ⟨_, v, ev, hv, rfl⟩

/-- Lift an edge from its final point. -/
theorem exists_track_reverse (h : p.app _ y = B.δ 0 e) : ∃ x, Tracks p e x y := by
  obtain ⟨v, hv, ev⟩ := hp.exists_lift (SimplexCategory.δ 0).op e y h
  exact ⟨_, v, ev, rfl, hv⟩

/-- The initial point determines the endpoint of a lift. -/
theorem unique_tgt (h : Tracks p e x y) (h' : Tracks p e x z) : y = z := by
  obtain ⟨v, ev, hv, rfl⟩ := h
  obtain ⟨w, ew, hw, rfl⟩ := h'
  exact congrArg (A.δ 0) (hp.ext (SimplexCategory.δ 1).op
    (ev.trans ew.symm) (hv.trans hw.symm))

/-- The final point determines the starting point of a lift. -/
theorem unique_src (h : Tracks p e x z) (h' : Tracks p e y z) : x = y := by
  obtain ⟨v, ev, rfl, hv⟩ := h
  obtain ⟨w, ew, rfl, hw⟩ := h'
  exact congrArg (A.δ 1) (hp.ext (SimplexCategory.δ 0).op
    (ev.trans ew.symm) (hv.trans hw.symm))

variable {b c d : B _⦋0⦌} {f : B.Edge b c} {g : B.Edge c d} {k : B.Edge b d}

/-- Transport around a triangle composes. -/
theorem tracks_comp (t : f.CompStruct g k)
    (hf : Tracks p f.edge x y) (hg : Tracks p g.edge y z) : Tracks p k.edge x z := by
  obtain ⟨v, ev, rfl, rfl⟩ := hf
  obtain ⟨a, ha, ea⟩ := hp.exists_lift (SimplexCategory.δ 2).op t.simplex v
    (ev.trans t.d₂.symm)
  change A.δ 2 a = v at ha
  subst v
  have e₀ : A.δ 0 (A.δ 0 a) = A.δ 0 (A.δ 1 a) := A.δ_comp_δ_self_apply (i := 0) a
  have e₁ : A.δ 0 (A.δ 2 a) = A.δ 1 (A.δ 0 a) :=
    A.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 from by decide) a
  have e₂ : A.δ 1 (A.δ 1 a) = A.δ 1 (A.δ 2 a) := A.δ_comp_δ_self_apply (i := 1) a
  have h : Tracks p g.edge (A.δ 0 (A.δ 2 a)) (A.δ 0 (A.δ 0 a)) :=
    ⟨A.δ 0 a, by rw [SSet.δ_naturality_apply, ea, t.d₀], e₁.symm, rfl⟩
  exact ⟨A.δ 1 a, by rw [SSet.δ_naturality_apply, ea, t.d₁],
    e₂, e₀.symm.trans (hp.unique_tgt h hg)⟩

/-- Transport along the second edge is determined by the first edge and diagonal. -/
theorem tracks_of_comp (t : f.CompStruct g k)
    (hf : Tracks p f.edge x y) (hk : Tracks p k.edge x z) : Tracks p g.edge y z := by
  obtain ⟨w, hw⟩ := hp.exists_track (e := g.edge) (hf.tgt.trans (f.tgt_eq.trans g.src_eq.symm))
  exact hp.unique_tgt (hp.tracks_comp t hf hw) hk ▸ hw

end EtaleHomotopy.CartesianCover
