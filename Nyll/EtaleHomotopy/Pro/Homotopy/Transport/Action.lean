/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Motion

/-!
# Action of the fundamental groupoid on cubical classes

Homotopies of paths extend across the collar and fix the boundary.
Composition follows by concatenating the free deformations realizing
the two successive changes of basepoint.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.Higher.Collar

variable {N : Type} [Fintype N] [Nonempty N]
  {X : Type*} [TopologicalSpace X] {x y z : X}

/-- Paths homotopic relative to their endpoints act identically. -/
theorem transport_homotopic {r s : Path x y} (h : r.Homotopic s) (a : HomotopyGroup N X x) :
    transport r N a = transport s N a := by
  obtain ⟨H⟩ := h
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  apply Quotient.sound
  change GenLoop.Homotopic (along r p) (along s p)
  refine ⟨{
    toFun := fun w ↦ paste (H.eval w.1) p 1 w.2
    continuous_toFun := ?_
    map_zero_left := fun z ↦ congrArg (fun q ↦ paste q p 1 z) H.eval_zero
    map_one_left := fun z ↦ congrArg (fun q ↦ paste q p 1 z) H.eval_one
    prop' := ?_ }⟩
  · unfold paste
    simp only [one_mul]
    refine Continuous.if_le (by fun_prop) (H.toHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_depth.comp continuous_snd)))
      (continuous_radius.comp continuous_snd) continuous_const ?_
    intro w hw
    change radius w.2 = _ at hw
    rw [depth_zero hw.le]
    exact (p.property _ (spread_mem hw.ge)).trans (H.source w.1).symm
  · intro t z hz
    exact (along (H.eval t) p).property z hz |>.trans ((along r p).property z hz).symm

/-- Transport respects composition of paths. -/
theorem transport_trans (r : Path x y) (s : Path y z) (a : HomotopyGroup N X x) :
    transport (r.trans s) N a = transport s N (transport r N a) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  let R := (Path.refl x).trans r
  let S := (Path.refl y).trans s
  have h : (R.trans S).Homotopic (r.trans s) :=
    (Path.Homotopic.refl_trans r).hcomp (Path.Homotopic.refl_trans s)
  refine (transport_homotopic h _).symm.trans (transport_homotopy _ (p := p)
    (q := along s (along r p)) ((motion r p).trans (motion s (along r p))) ?_)
  intro t w hw
  exact trace_trans (r := R) (s := S) (a := w) _ _
    (fun u ↦ motion_trace r p u w hw) (fun u ↦ motion_trace s (along r p) u w hw) t

end EtaleHomotopy.Higher.Collar
