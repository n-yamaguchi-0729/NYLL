/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Closed

/-!
# Pasting a map and a homotopy over a closed subspace

If a parametrized point of the cylinder is always in its base or
its sides, evaluate the given compatible maps on those two closed
subspaces. The result depends continuously on the parameter.
-/

@[expose] public section

noncomputable section

open Topology
open scoped unitInterval

namespace EtaleHomotopy.CW

variable {A B K Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace K] [TopologicalSpace Z] {i : A → B}

/-- Paste compatible data over two closed subsets covering the parameter space. -/
theorem paste_over {L : Type*} [TopologicalSpace L] [LocallyCompactSpace L] {S : Set K}
    (hi : IsClosedEmbedding i) (hS : IsClosed S) (f : C(K, Z)) (H : C(A, C(L, Z)))
    (q : C(K, B)) (t : C(K, L)) (h : ∀ k ∈ S, ∀ a, q k = i a → H a (t k) = f k)
    (hqt : ∀ k, k ∈ S ∨ q k ∈ Set.range i) :
    ∃ g : C(K, Z), (∀ k ∈ S, g k = f k) ∧
      ∀ k a, q k = i a → g k = H a (t k) := by
  classical
  let e := hi.isEmbedding.toHomeomorph
  let g (k : K) := if hq : q k ∈ Set.range i then H (e.symm ⟨q k, hq⟩) (t k) else f k
  have side (k : K) (a : A) (hk : q k = i a) : g k = H a (t k) := by
    have hq : q k ∈ Set.range i := ⟨a, hk.symm⟩
    have he : e.symm ⟨q k, hq⟩ = a :=
      e.symm_apply_eq.mpr (Subtype.ext hk)
    unfold g
    rw [dite_eq_left hq, he]
  have base (k : K) (hk : k ∈ S) : g k = f k := by
    by_cases hq : q k ∈ Set.range i
    · obtain ⟨a, ha⟩ := hq
      rw [side k a ha.symm, h k hk a ha.symm]
    · unfold g
      rw [dite_eq_right hq]
  refine ⟨⟨g, ?_⟩, base, side⟩
  let T := q ⁻¹' Set.range i
  have hs : ContinuousOn g S :=
    f.continuous.continuousOn.congr fun k hk ↦ base k hk
  have ht : ContinuousOn g T := by
    rw [continuousOn_iff_continuous_domRestrict]
    let d : T → Set.range i := fun k ↦ ⟨q k, k.property⟩
    have hd : Continuous d := (q.continuous.comp continuous_subtypeVal).subtype_mk _
    have he : T.domRestrict g = fun k ↦ H (e.symm (d k)) (t k) :=
      funext fun k ↦ dite_eq_left k.property
    rw [he]
    fun_prop
  apply continuousOn_univ.mp
  rw [show Set.univ = S ∪ T from Set.eq_univ_of_forall hqt |>.symm]
  exact hs.union_of_isClosed ht hS (hi.isClosed_range.preimage q.continuous)

/-- Paste compatible data on the base and the sides of a cylinder. -/
theorem paste (hi : IsClosedEmbedding i) (f : C(B, Z)) (H : C(A, C(I, Z)))
    (h : ∀ a, H a 0 = f (i a)) (q : C(K, B)) (t : C(K, I))
    (hqt : ∀ k, t k = 0 ∨ q k ∈ Set.range i) :
    ∃ g : C(K, Z), (∀ k, t k = 0 → g k = f (q k)) ∧
      ∀ k a, q k = i a → g k = H a (t k) := by
  apply paste_over hi (isClosed_eq t.continuous (continuous_const (y := (0 : I))))
    (f.comp q) H q t _ hqt
  intro k hk a ha
  change t k = 0 at hk
  rw [ContinuousMap.comp_apply, hk, h, ha]

end EtaleHomotopy.CW
