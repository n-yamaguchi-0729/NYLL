/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Action
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Transport

/-!
# Products and change of basepoint

Two families with the same boundary trace concatenate along a cube
coordinate. Apply this to the collar motions to show that transport
is a group isomorphism.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.Higher.Collar

variable {N : Type} [DecidableEq N] {X : Type*} [TopologicalSpace X]
  {x y : X} (r : Path x y) {p q : Ω^ N X x} {p' q' : Ω^ N X y}

/-- A based loop at an intermediate time of a moving family. -/
def atTime (H : p.val.Homotopy p'.val) (e : ∀ t z, z ∈ Cube.boundary N → H (t, z) = r t)
    (t : I) : Ω^ N X (r t) := ⟨H.curry t, e t⟩

private theorem transAt_continuous (i : N) (H : p.val.Homotopy p'.val)
    (K : q.val.Homotopy q'.val) (e : ∀ t z, z ∈ Cube.boundary N → H (t, z) = r t)
    (f : ∀ t z, z ∈ Cube.boundary N → K (t, z) = r t) :
    Continuous (fun w : I × (N → I) ↦
      GenLoop.transAt i (atTime r H e w.1) (atTime r K f w.1) w.2) := by
  change Continuous fun w : I × (N → I) ↦ if (w.2 i : ℝ) ≤ 1 / 2 then
    H (w.1, Function.update w.2 i (clip (2 * w.2 i))) else
    K (w.1, Function.update w.2 i (clip (2 * w.2 i - 1)))
  refine Continuous.if_le (H.continuous.comp (continuous_fst.prodMk
    (continuous_snd.update i (continuous_clip.comp (by fun_prop)))))
    (K.continuous.comp (continuous_fst.prodMk
      (continuous_snd.update i (continuous_clip.comp (by fun_prop)))))
    (by fun_prop) continuous_const ?_
  intro w h
  change (w.2 i : ℝ) = 1 / 2 at h
  rw [e _ _ (by
    refine ⟨i, Or.inr ?_⟩
    rw [Function.update_self, clip_one (by linarith)]), f _ _ (by
    refine ⟨i, Or.inl ?_⟩
    rw [Function.update_self, clip_zero (by linarith)])]

variable [Fintype N] [Nonempty N]

/-- Transport a coordinatewise concatenation through two moving families. -/
theorem transport_transAt (i : N) (H : p.val.Homotopy p'.val)
    (K : q.val.Homotopy q'.val) (e : ∀ t z, z ∈ Cube.boundary N → H (t, z) = r t)
    (f : ∀ t z, z ∈ Cube.boundary N → K (t, z) = r t) :
    transport r N (Quotient.mk'' (GenLoop.transAt i p q)) =
      Quotient.mk'' (GenLoop.transAt i p' q') := by
  refine transport_homotopy r (p := GenLoop.transAt i p q) (q := GenLoop.transAt i p' q')
    { toFun := fun w ↦ GenLoop.transAt i (atTime r H e w.1) (atTime r K f w.1) w.2
      continuous_toFun := transAt_continuous r i H K e f
      map_zero_left := ?_
      map_one_left := ?_ }
    (fun t z hz ↦ (GenLoop.transAt i (atTime r H e t) (atTime r K f t)).property z hz)
  · intro z
    change GenLoop.transAt i _ _ z = GenLoop.transAt i p q z
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split
    · exact H.apply_zero _
    · exact K.apply_zero _
  · intro z
    change GenLoop.transAt i _ _ z = GenLoop.transAt i p' q' z
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split
    · exact H.apply_one _
    · exact K.apply_one _

/-- Change of basepoint respects multiplication. -/
theorem transport_mul (a b : HomotopyGroup N X x) :
    transport r N (a * b) = transport r N a * transport r N b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  let i := Classical.arbitrary N
  refine Eq.trans (congrArg (transport r N)
    (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))) ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := along r p) (q := along r q)).symm
  refine (transport_homotopic (Path.Homotopic.refl_trans r) _).symm.trans ?_
  exact transport_transAt _ i (motion r q) (motion r p) (motion_trace r q) (motion_trace r p)

/-- The group isomorphism on cubical homotopy groups induced by a path. -/
def transportEquiv (N : Type) [Fintype N] [DecidableEq N] [Nonempty N] :
    HomotopyGroup N X x ≃* HomotopyGroup N X y where
  toEquiv := transport r N
  map_mul' := transport_mul r

end EtaleHomotopy.Higher.Collar
