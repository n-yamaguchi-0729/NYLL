/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.PathMatch
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Restriction

/-!
# Returning from a constant boundary

Suppose the prescribed boundary and the map downstairs vary compatibly
along a path. A relative lift at the end gives a relative lift at the
start. Lift the reverse boundary path, then use endpoint adjustment
to cancel the two opposite boundary traces.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval

namespace EtaleHomotopy.CW.PathMatch

/-- Agreement of relative path classes is compatible with concatenation. -/
theorem concat {X : Type*} [TopologicalSpace X] {x y z x' y' z' : X}
    {P : Path x y} {Q : Path x' y'} {R : Path y z} {S : Path y' z'}
    (h : PathMatch P Q) (h' : PathMatch R S) : PathMatch (P.trans R) (Q.trans S) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨_, rfl, h'⟩ := h'
  exact ⟨rfl, rfl, h.hcomp h'⟩

end EtaleHomotopy.CW.PathMatch

namespace EtaleHomotopy.CellLift

open CW

variable {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V]

private theorem cancels {a b : V} (K : Path a b) :
    PathMatch (K.trans ((Path.refl b).trans K.symm)) (Path.refl a) :=
  ⟨rfl, rfl, ((Path.Homotopic.refl K).hcomp (Path.Homotopic.refl_trans K.symm)).trans
    (Path.Homotopic.trans_symm K)⟩

/-- Move a solution of a relative lifting problem backwards through a
compatible path of boundary conditions and target maps. -/
theorem reverse_trace {p : C(X, Y)} {q : C(U, V)} (hp : LiftsPaths p) (hq : LiftsPaths q)
    (u : C(X, U)) (v : C(Y, V)) (comm : ∀ x, q (u x) = v (p x))
    {a b : Y} {x y : U} (K : Path a b) (P : Path x y) (hP : ∀ t, q (P t) = v (K t))
    (l : X) (hl : p l = b) (R : Path (u l) y) (hR : ∀ t, q (R t) = v b) :
    ∃ e : X, p e = a ∧ ∃ T : Path (u e) x, ∀ t, q (T t) = v a := by
  obtain ⟨e, J, hJ⟩ := hp.lift l a (K.symm.cast hl rfl)
  have he : p e = a := (congrArg p J.target.symm).trans ((hJ 1).trans K.symm.target)
  let M := K.map v.continuous
  let L := J.symm.map u.continuous
  have hL : PathMatch (L.map q.continuous) M := by
    apply PathMatch.of_pointwise
    intro t
    have hj : p (J (σ t)) = K (σ (σ t)) := hJ (σ t)
    rw [unitInterval.symm_symm] at hj
    exact (comm _).trans (congrArg v hj)
  have hR' : PathMatch (R.map q.continuous) (Path.refl (v b)) :=
    PathMatch.of_pointwise hR
  have hP' : PathMatch (P.symm.map q.continuous) M.symm :=
    PathMatch.of_pointwise (fun t ↦ hP (σ t))
  let W := L.trans (R.trans P.symm)
  have hw : PathMatch (W.map q.continuous) (Path.refl (v a)) := by
    unfold W
    rw [Path.map_trans, Path.map_trans]
    exact (hL.concat (hR'.concat hP')).trans (cancels M)
  obtain ⟨ha, hb, h⟩ := hw
  obtain ⟨T, hT⟩ := hq.adjust W _ h
  exact ⟨e, he, T, fun t ↦ congrArg (fun w : Path (q (u e)) (q x) ↦ w t) hT⟩

end EtaleHomotopy.CellLift
