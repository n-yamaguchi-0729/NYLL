/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Restriction
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Equivalence

/-!
# Lifting compatible maps and homotopies through a rectangle

In a commuting square with horizontal homotopy equivalences and vertical
restriction maps, a point and a path downstairs determine a compatible
point and path upstairs. The new path lifts the prescribed path exactly.
This exactness is useful for passing to sequential colimits.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace EtaleHomotopy.CW

private theorem cancel_path {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (P : Path x y) (Q : Path x z) :
    (P.trans (P.symm.trans Q)).Homotopic Q :=
  (Path.Homotopic.trans_assoc P P.symm Q).symm.trans
    (((Path.Homotopic.trans_symm P).hcomp (Path.Homotopic.refl Q)).trans
      (Path.Homotopic.refl_trans Q))

variable {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V]
  {p : C(X, Y)} {q : C(U, V)} {u : C(U, X)} {v : C(V, Y)}

/-- Rectify a path across a square of homotopy equivalences and restrictions. -/
theorem rectangle (hp : LiftsPaths p) (hq : LiftsPaths q) (hu : EquivMap u)
    (hv : EquivMap v) (comm : ∀ a, p (u a) = v (q a))
    (x : X) (b : V) (H : Path (p x) (v b)) :
    ∃ a : U, q a = b ∧ ∃ P : Path x (u a), ∀ t, p (P t) = H t := by
  obtain ⟨a, ⟨K⟩⟩ := hu.exists_path x
  let k := K.map p.continuous
  let D := k.symm.trans H
  obtain ⟨R, hR⟩ := hv.lift_path (q a) b (D.cast (comm a).symm rfl)
  obtain ⟨a', L, hL⟩ := hq.lift a b R
  have he : q a' = b := (congrArg q L.target.symm).trans ((hL 1).trans R.target)
  have hf := (comm a').trans (congrArg v he)
  have hr := hR.pathCast (comm a) hf
  have heq : (R.map v.continuous).cast (comm a) hf =
      (L.map u.continuous).map p.continuous := by
    apply Path.ext
    funext t
    exact (congrArg v (hL t).symm).trans (comm (L t)).symm
  rw [heq] at hr
  have h : ((K.trans (L.map u.continuous)).map p.continuous).Homotopic (H.cast rfl hf) := by
    rw [Path.map_trans]
    exact ((Path.Homotopic.refl k).hcomp hr).trans (cancel_path k (H.cast rfl hf))
  obtain ⟨P, hP⟩ := hp.adjust _ _ h
  exact ⟨a', he, P, fun t ↦ congrArg (fun w : Path (p x) (p (u a')) ↦ w t) hP⟩

end EtaleHomotopy.CW
