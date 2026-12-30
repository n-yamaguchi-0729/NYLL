/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Surface
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Map

/-!
# Cubical loops on a boundary with constant complementary faces

An extension across the entire cube gives a based null homotopy of the
top face by slicing. Conversely, a based null homotopy on the top face
pastes with the constant homotopy on all other faces.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.CellLift.Surface

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
  (h : C(Surface n, X)) (hs : ∀ z ∈ side n, h z = x)

/-- The top face as a based cubical loop. -/
def loop : Ω^ (Fin n) X x :=
  ⟨h.comp top, fun _ hz ↦ hs _ (top_mem_side hz)⟩

/-- Slicing a filling in the first coordinate contracts the top face. -/
theorem loop_null (k : C(Box (n + 1), X)) (hk : ∀ z : Surface n, k z.val = h z) :
    GenLoop.Homotopic (loop h hs) GenLoop.const := by
  refine ⟨{
    toFun := fun p ↦ k (join (σ p.1) p.2)
    continuous_toFun := k.continuous.comp
      (continuous_join (unitInterval.continuous_symm.comp continuous_fst) continuous_snd)
    map_zero_left := fun z ↦ ?_
    map_one_left := fun z ↦ ?_
    prop' := fun t z hz ↦ ?_ }⟩
  · rw [unitInterval.symm_zero]
    exact hk (top z)
  · rw [unitInterval.symm_one]
    let p : Surface n := ⟨join 0 z, join_mem (Or.inl rfl)⟩
    exact (hk p).trans (hs p (Or.inl rfl))
  · let p : Surface n := ⟨join (σ t) z, join_mem (Or.inr (Or.inr hz))⟩
    have hp : p ∈ side n :=
      Or.inr (show tail (join (σ t) z) ∈ Cube.boundary (Fin n) by rw [tail_join]; exact hz)
    exact (hk p).trans ((hs p hp).trans ((loop h hs).property z hz).symm)

/-- A based contraction of the top face extends by the constant map on
the other faces. -/
theorem null_of_loop (e : GenLoop.Homotopic (loop h hs) GenLoop.const) :
    h.Homotopic (ContinuousMap.const _ x) := by
  classical
  obtain ⟨H⟩ := e
  let F (p : I × Surface n) := if p.2.val 0 = 1 then H (p.1, tail p.2.val) else x
  have hf (t : I) (z : Surface n) (hz : z ∈ side n) : F (t, z) = x := by
    unfold F
    split
    · next he =>
      have htail : tail z.val ∈ Cube.boundary (Fin n) :=
        Or.resolve_left hz (fun he' ↦ one_ne_zero (he.symm.trans he'))
      exact (H.eq_fst t htail).trans ((loop h hs).property _ htail)
    · rfl
  refine ⟨⟨⟨F, ?_⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · let T := {p : I × Surface n | p.2.val 0 = 1}
    let S : Set (I × Surface n) := Prod.snd ⁻¹' side n
    have ht : ContinuousOn F T := by
      have h' : Continuous (fun p : I × Surface n ↦ H (p.1, tail p.2.val)) :=
        H.continuous.comp (continuous_fst.prodMk
          (continuous_tail.comp (continuous_subtypeVal.comp continuous_snd)))
      exact h'.continuousOn.congr fun p hp ↦ ite_eq_left hp
    have hS : ContinuousOn F S :=
      (continuous_const (y := x)).continuousOn.congr fun p hp ↦ hf _ _ hp
    apply continuousOn_univ.mp
    rw [show Set.univ = T ∪ S from (Set.eq_univ_of_forall fun p ↦ cases_point p.2).symm]
    exact ht.union_of_isClosed hS (isClosed_eq
      ((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd)) continuous_const)
      ((isClosed_side n).preimage continuous_snd)
  · rcases cases_point z with hz | hz
    · exact (ite_eq_left hz).trans ((H.apply_zero _).trans (congrArg h (top_tail hz)))
    · exact (hf _ _ hz).trans (hs _ hz).symm
  · rcases cases_point z with hz | hz
    · exact (ite_eq_left hz).trans (H.apply_one _)
    · exact hf _ _ hz

end EtaleHomotopy.CellLift.Surface
