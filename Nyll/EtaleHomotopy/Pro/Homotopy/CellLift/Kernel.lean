/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.SurfaceLoop
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.BoundaryHomotopy

/-!
# Killing the boundary obstruction

After collapsing the complementary faces, the boundary map represents
a based cubical loop. Its composite with a map admitting a filling is
null. The kernel condition now contracts the boundary after passage
to the next space. In dimension zero only path connectedness is needed.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.CellLift

open Higher

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [PathConnectedSpace C] {n : ℕ} (u : C(A, B)) (α : C(A, C))
  (ker : ∀ x : A, ∀ [NeZero n], (Higher.map (Fin n) u (x := x) rfl).ker ≤
    (Higher.map (Fin n) α (x := x) rfl).ker)

private theorem dim_zero {y : C} (p : Ω^ (Fin 0) C y) :
    GenLoop.Homotopic p GenLoop.const := by
  let P := (PathConnectedSpace.joined (p 0) y).somePath
  exact ⟨{
    toFun := fun z ↦ P z.1
    continuous_toFun := P.continuous.comp continuous_fst
    map_zero_left := fun z ↦ P.source.trans (congrArg p.val (Subsingleton.elim _ z))
    map_one_left := fun _ ↦ P.target
    prop' := fun _ _ h ↦ Fin.elim0 h.choose }⟩

include ker

/-- The kernel condition on based homotopy groups applied to an explicit loop. -/
theorem kernel_loop {x : A} (p : Ω^ (Fin n) A x)
    (h : GenLoop.Homotopic (mapLoop u (x := x) rfl p) GenLoop.const) :
    GenLoop.Homotopic (mapLoop α (x := x) rfl p) GenLoop.const := by
  cases n with
  | zero => exact dim_zero _
  | succ n =>
    let a : HomotopyGroup (Fin (n + 1)) A x := Quotient.mk'' p
    have ha : Higher.map (Fin (n + 1)) u (x := x) rfl a = 1 := by
      rw [HomotopyGroup.one_def]
      exact Quotient.sound h
    have hb : Higher.map (Fin (n + 1)) α (x := x) rfl a = 1 := ker x ha
    rw [HomotopyGroup.one_def] at hb
    exact Quotient.exact hb

/-- A boundary map extending after `u` is null after `α`. -/
theorem kernel_surface (h : C(Surface n, A)) (k : C(Box (n + 1), B))
    (hk : ∀ z : Surface n, k z.val = u (h z)) :
    (α.comp h).Homotopic (ContinuousMap.const _ (α (h (Surface.origin n)))) := by
  let h' := h.comp Surface.collapse
  let x := h (Surface.origin n)
  have hs (z : Surface n) (hz : z ∈ Surface.side n) : h' z = x :=
    congrArg h (Surface.squash_side hz)
  have hs' (z : Surface n) (hz : z ∈ Surface.side n) : (u.comp h') z = u x :=
    congrArg u (hs z hz)
  have hs'' (z : Surface n) (hz : z ∈ Surface.side n) : (α.comp h') z = α x :=
    congrArg α (hs z hz)
  have hp := Surface.loop_null (u.comp h') hs' (k.comp Surface.collapseBox)
    (fun z ↦ hk (Surface.collapse z))
  have hq := kernel_loop u α ker (Surface.loop h' hs) hp
  have e : (α.comp h).Homotopic (α.comp h') :=
    ⟨(Homotopy.refl (α.comp h)).comp Surface.homotopy⟩
  exact e.trans (Surface.null_of_loop (α.comp h') hs'' hq)

end EtaleHomotopy.CellLift
