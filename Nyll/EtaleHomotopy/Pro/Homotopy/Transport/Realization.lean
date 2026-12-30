/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Action
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Homeomorphism
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Adjustment

/-!
# Realizing transport by a moving family

A path and a pair of based loops admit a family with exactly the
prescribed boundary trace if and only if transport takes the first
class to the second. Adjust a collar motion relative to both endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Higher.Collar

open CellLift

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {x y : X}
  {p : Ω^ (Fin n) X x} {q : Ω^ (Fin n) X y}

private theorem adjust_trace {s r : Path x y} (h : s.Homotopic r)
    (H : p.val.Homotopy q.val) (e : ∀ t z, z ∈ Cube.boundary (Fin n) → H (t, z) = s t) :
    ∃ K : p.val.Homotopy q.val, ∀ t z, z ∈ Cube.boundary (Fin n) → K (t, z) = r t := by
  obtain ⟨J⟩ := h
  let f : C(Cell.ambient.{u} n, C(I, X)) :=
    (ContinuousMap.curry (H.toContinuousMap.comp ContinuousMap.prodSwap)).comp
      (disk n).symm.toContinuousMap
  let g := ContinuousMap.const (Cell.shell.{u} n) J.toHomotopy.toContinuousMap
  have h₀ (a : Cell.shell.{u} n) (t : I) : g a (0, t) = f (Cell.inclusion n a) t :=
    (J.toHomotopy.apply_zero t).trans
      (e _ _ ((disk_symm_mem _).mpr (Set.mem_range_self a))).symm
  obtain ⟨G, hG, hG', hG''⟩ := CW.adjust (∂Δ[n]).ι (Z := TopCat.of X) f g h₀
    (fun _ t ↦ (J.source t).trans (J.source 0).symm)
    (fun _ t ↦ (J.target t).trans (J.target 0).symm)
  have he (z : Fin n → I) (t : I) : f (disk n z) t = H (t, z) :=
    congrArg (fun u ↦ H (t, u)) ((disk n).symm_apply_apply z)
  refine ⟨{
    toFun := fun w ↦ G (disk n w.2) w.1
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ (hG _).trans ((he z 0).trans (H.apply_zero z))
    map_one_left := fun z ↦ (hG' _).trans ((he z 1).trans (H.apply_one z)) }, ?_⟩
  intro t z hz
  obtain ⟨a, ha⟩ := (disk_mem.{u} z).mpr hz
  change G (disk n z) t = r t
  rw [← ha]
  exact (hG'' a t).trans (J.toHomotopy.apply_one t)

/-- Transport is characterized by free families with the given boundary trace. -/
theorem transport_homotopy_iff (r : Path x y) :
    transport r (Fin n) (Quotient.mk'' p) = Quotient.mk'' q ↔
      ∃ H : p.val.Homotopy q.val, ∀ t z, z ∈ Cube.boundary (Fin n) → H (t, z) = r t := by
  constructor
  · intro he
    have h : GenLoop.Homotopic (along r p) q := Quotient.exact he
    obtain ⟨K⟩ := h
    let R := (Path.refl x).trans r
    have e : (R.trans (Path.refl y)).Homotopic r :=
      (Path.Homotopic.trans_refl R).trans (Path.Homotopic.refl_trans r)
    refine adjust_trace e ((motion r p).trans K.toHomotopy) ?_
    intro t z hz
    exact trace_trans (r := R) (s := Path.refl y) (a := z) _ _
      (fun u ↦ motion_trace r p u z hz)
      (fun u ↦ (K.eq_fst u hz).trans ((along r p).property z hz)) t
  · rintro ⟨H, e⟩
    exact transport_homotopy _ H e

end EtaleHomotopy.Higher.Collar
