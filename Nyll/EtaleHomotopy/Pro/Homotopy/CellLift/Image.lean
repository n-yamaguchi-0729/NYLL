/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Homeomorphism
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Map

/-!
# Lifting a cell with constant boundary

With constant boundary data the lifting problem is precisely an
image condition in the homotopy group of the next dimension.
Use the cubical coordinates of the disk to take representatives.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.CellLift

open Cell Higher

variable {D E F : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]
  {m : ℕ} [NeZero m] (δ : C(D, F)) (w : C(E, F)) (d : D) (e : E) (hd : δ d = w e)

/-- A cell with fixed boundary gives a based cube. -/
def diskLoop (k : C(ambient.{u} m, D)) (hk : ∀ a, k (inclusion m a) = d) :
    Ω^ (Fin m) D d :=
  ⟨k.comp (disk m).toContinuousMap, fun x hx ↦ by
    obtain ⟨a, ha⟩ := (disk_mem.{u} x).mpr hx
    exact (congrArg k ha.symm).trans (hk a)⟩

/-- Realize a chosen lift of a based homotopy class on the simplex itself. -/
theorem image_disk (im : ∀ p : HomotopyGroup (Fin m) D d,
    ∃ q : HomotopyGroup (Fin m) E e, Higher.map _ δ hd p = Higher.map _ w rfl q)
    (k : C(ambient.{u} m, D)) (hk : ∀ a, k (inclusion m a) = d) :
    ∃ l : C(ambient.{u} m, E), (∀ a, l (inclusion m a) = e) ∧
      (w.comp l).HomotopicRel (δ.comp k) (Set.range (inclusion m)) := by
  let p := diskLoop d k hk
  obtain ⟨q, hq⟩ := im (Quotient.mk'' p)
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep q
  have h : GenLoop.Homotopic (mapLoop w (x := e) rfl Q) (mapLoop δ hd p) :=
    Quotient.exact hq.symm
  obtain ⟨H⟩ := h
  let l := Q.val.comp (disk.{u} m).symm.toContinuousMap
  refine ⟨l, fun a ↦ Q.property _ ((disk_symm_mem _).mpr (Set.mem_range_self a)), ?_⟩
  refine ⟨{
    toFun := fun z ↦ H (z.1, (disk m).symm z.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk ((disk m).symm.continuous.comp continuous_snd))
    map_zero_left := fun x ↦ H.apply_zero _
    map_one_left := fun x ↦ ?_
    prop' := fun t x hx ↦ H.eq_fst t ((disk_symm_mem x).mpr hx) }⟩
  exact (H.apply_one _).trans (congrArg (δ.comp k) ((disk m).apply_symm_apply x))

end EtaleHomotopy.CellLift
