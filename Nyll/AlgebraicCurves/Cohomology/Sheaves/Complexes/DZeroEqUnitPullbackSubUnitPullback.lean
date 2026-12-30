/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! # Refinement independence in degree one

Work in the full Čech complex. On each source open the target charts
containing its image form a simplex, so both refinements can be compared
by evaluating the same cocycle on a single edge at every vertex.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf

namespace Refinement

variable {R S : Type u} [CommRing R] [CommRing S] {X Y : Scheme.{u}}
  (πX : X ⟶ Spec (.of S)) {πY : Y ⟶ Spec (.of R)}
  (h : X ⟶ Y) (K : Y.OrderedAffineCover) {W : X.Opens}

/-- Chart indices whose inverse images contain the chosen open. -/
abbrev Vertex (W : X.Opens) := {i : K.ι // W ≤ h ⁻¹ᵁ K.U i}

theorem inside {q : ℕ} (t : Fin (q + 1) → Vertex h K W) :
    W ≤ h ⁻¹ᵁ Stacks.CechKunneth.inter K.U (fun j => (t j).val) := by
  unfold Stacks.CechKunneth.inter
  rw [Stacks.Cech.preimage_iInf]
  exact le_iInf fun j => (t j).property

variable (z : (unit πY).ocochain K 1)

/-- Evaluate the pulled back cochain on an ordered pair of vertices. -/
def edge (a b : Vertex h K W) : (unit πX).obj W :=
  along πX πY h (inside h K (q := 1) ![a, b]) (z _)

theorem edge_eq (t : K.OIdx 1) (e : W ≤ h ⁻¹ᵁ Stacks.CechKunneth.inter K.U t) (a b : Vertex h K W)
    (ha : t 0 = a.val) (hb : t 1 = b.val) :
    along πX πY h e (z t) = edge πX h K z a b := by
  have eq : t = fun j => (![a, b] j).val := by
    funext j
    fin_cases j
    · exact ha
    · exact hb
  subst t
  rfl

theorem restrict {T : X.Opens} (e : T ≤ W) (a b : Vertex h K W) :
    (unit πX).res e (edge πX h K z a b) =
      edge πX h K z ⟨a.val, e.trans a.property⟩ ⟨b.val, e.trans b.property⟩ := by
  let t : K.OIdx 1 := fun j => (![a, b] j).val
  have i := inside h K (q := 1) ![a, b]
  rw [← edge_eq πX h K z t (e.trans i) ⟨a.val, e.trans a.property⟩
    ⟨b.val, e.trans b.property⟩ rfl rfl]
  change (h.appLE (Stacks.CechKunneth.inter K.U t) W i ≫
    X.presheaf.map (homOfLE e).op).hom (z t) = _
  rw [Scheme.Hom.appLE_map]; rfl

theorem triangle (hz : Stacks.CechKunneth.d (unit πY).cechBasePresheaf K.U 1 z = 0)
    (a b c : Vertex h K W) :
    edge πX h K z b c + edge πX h K z a b = edge πX h K z a c := by
  let t : K.OIdx 2 := fun j => (![a, b, c] j).val
  have i : W ≤ h ⁻¹ᵁ Stacks.CechKunneth.inter K.U t := inside h K (q := 2) ![a, b, c]
  have face (j : Fin 3) (v w : Vertex h K W)
      (hv : K.oface t j 0 = v.val) (hw : K.oface t j 1 = w.val) :
      along πX πY h i ((unit πY).res (Stacks.CechKunneth.inter_le_comp K.U j.succAbove t)
        (z (K.oface t j))) =
        edge πX h K z v w := by
    have le := i.trans (h.preimage_mono (Stacks.CechKunneth.inter_le_comp K.U j.succAbove t))
    erw [along_res h i _ le]
    exact edge_eq πX h K z _ le v w hv hw
  have closed := congrArg (along πX πY h i) (congrFun hz t)
  rw [od_apply, Fin.sum_univ_three, Pi.zero_apply] at closed
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_zsmul,
    neg_one_zsmul, map_add, map_neg] at closed
  rw [face 0 b c rfl rfl, face 1 a c rfl rfl, face 2 a b rfl rfl] at closed
  apply sub_eq_zero.mp
  erw [map_zero] at closed
  rw [← closed]
  abel

end Refinement

open Refinement in
theorem exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero
    {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam lam' : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (hlam' : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam' w))
    (z : (OModulePresheaf.unit πY).cochain 𝒦 1) (hz : (OModulePresheaf.unit πY).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit πX).cochain 𝒲 0,
      (OModulePresheaf.unit πX).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam 1 z - OModulePresheaf.unitPullback
          (πX := πX) h 𝒲 𝒦 lam' hlam' 1 z := by
  let c := (unit πY).oext 𝒦 1 z
  have closed : Stacks.CechKunneth.d (unit πY).cechBasePresheaf 𝒦.U 1 c = 0 := by
    refine (CechCochains.c_chainMap 𝒦.U (unit πY).cechAb 1 z).symm.trans ?_
    exact (congrArg ((unit πY).oext 𝒦 2) hz).trans (map_zero _)
  let x {q : ℕ} (s : 𝒲.Idx q) (j : Fin (q + 1)) : Vertex h 𝒦 (𝒲.inter s) :=
    ⟨lam (s.val j), (𝒲.inter_le s j).trans (hlam _)⟩
  let y {q : ℕ} (s : 𝒲.Idx q) (j : Fin (q + 1)) : Vertex h 𝒦 (𝒲.inter s) :=
    ⟨lam' (s.val j), (𝒲.inter_le s j).trans (hlam' _)⟩
  refine ⟨fun s => edge πX h 𝒦 c (y s 0) (x s 0), ?_⟩
  funext s
  rw [d_apply, Fin.sum_univ_two, Pi.sub_apply]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]
  have left : unitPullback (πX := πX) h 𝒲 𝒦 lam hlam 1 z s =
      edge πX h 𝒦 c (x s 0) (x s 1) :=
    edge_eq πX h 𝒦 c (lam ∘ s.val) (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam s.val)
      (x s 0) (x s 1) rfl rfl
  have right : unitPullback (πX := πX) h 𝒲 𝒦 lam' hlam' 1 z s =
      edge πX h 𝒦 c (y s 0) (y s 1) :=
    edge_eq πX h 𝒦 c (lam' ∘ s.val) (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam' hlam' s.val)
      (y s 0) (y s 1) rfl rfl
  erw [left, right, sub_eq_sub_iff_add_eq_add]
  erw [Refinement.restrict, Refinement.restrict]
  exact (triangle πX h 𝒦 c closed (y s 0) (y s 1) (x s 1)).trans
    (triangle πX h 𝒦 c closed (y s 0) (x s 0) (x s 1)).symm

end AlgebraicGeometry.OModulePresheaf
