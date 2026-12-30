/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Transport

/-!
# The moving boundary of a cubical loop

The common boundary trace of a free homotopy identifies its endpoint
classes by change of basepoint. Conversely, the collar construction
itself is reached by such a homotopy after an initial stationary interval.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.Higher.Collar

variable {N : Type} [Fintype N] [Nonempty N]
  {X : Type*} [TopologicalSpace X] {x y : X}

/-- A moving family of based cubes determines the change of basepoint
along its boundary path. -/
theorem transport_homotopy (r : Path x y) {p : Ω^ N X x} {q : Ω^ N X y}
    (H : p.val.Homotopy q.val) (e : ∀ t z, z ∈ Cube.boundary N → H (t, z) = r t) :
    transport r N (Quotient.mk'' p) = Quotient.mk'' q :=
  (Quotient.sound (along_of_homotopy r H e)).symm

/-- A constant path acts by the identity. -/
theorem transport_refl (x : X) (a : HomotopyGroup N X x) :
    transport (Path.refl x) N a = a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  exact transport_homotopy _ (p := p) (q := p) (Homotopy.refl p.val)
    (fun _ z hz ↦ p.property z hz)

omit [Fintype N] [Nonempty N] in
/-- Boundary traces concatenate when homotopies do. -/
theorem trace_trans {A : Type*} [TopologicalSpace A] {z : X} {r : Path x y} {s : Path y z}
    {f g h : C(A, X)} (H : f.Homotopy g) (K : g.Homotopy h) {a : A}
    (hH : ∀ t, H (t, a) = r t) (hK : ∀ t, K (t, a) = s t) (t : I) :
    H.trans K (t, a) = r.trans s t := by
  rw [Homotopy.trans_apply, Path.trans_apply]
  split
  · exact hH _
  · exact hK _

/-- The compressed cube, constant outside the central half. -/
def small (p : Ω^ N X x) : C(N → I, X) :=
  ⟨fun z ↦ p (spread z), by fun_prop⟩

omit [Fintype N] [Nonempty N] in
/-- Expand the outer collar while keeping its image constant. -/
def shrink (p : Ω^ N X x) : p.val.Homotopy (small p) where
  toFun w := p (fun i ↦ mix w.1 (w.2 i) (spread w.2 i))
  continuous_toFun := by fun_prop
  map_zero_left z := by
    simp only [mix_zero]
    rfl
  map_one_left z := by
    simp only [mix_one]
    rfl

/-- Move the boundary along the chosen path using the collar. -/
def glide (r : Path x y) (p : Ω^ N X x) : (small p).Homotopy (along r p).val where
  toFun w := paste r p w.1 w.2
  continuous_toFun := paste_continuous r continuous_const continuous_fst continuous_snd
  map_zero_left z := by
    change paste r p 0 z = p (spread z)
    unfold paste
    split
    · rfl
    · next h =>
      rw [zero_mul, r.source]
      exact (p.property _ (spread_mem (le_of_not_ge h))).symm
  map_one_left _ := rfl

/-- A free homotopy from a loop to its collar transport. -/
def motion (r : Path x y) (p : Ω^ N X x) : p.val.Homotopy (along r p).val :=
  (shrink p).trans (glide r p)

/-- Its boundary is stationary during the initial compression. -/
theorem motion_trace (r : Path x y) (p : Ω^ N X x) (t : I) (z : N → I)
    (hz : z ∈ Cube.boundary N) : motion r p (t, z) = (Path.refl x).trans r t :=
  trace_trans (r := Path.refl x) (s := r) (a := z) (shrink p) (glide r p)
    (fun t ↦ p.property _ (mix_mem hz t))
    (fun t ↦ paste_boundary r p t hz) t

end EtaleHomotopy.Higher.Collar
