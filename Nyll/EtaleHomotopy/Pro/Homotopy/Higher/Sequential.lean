/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Avoid
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Compact

/-!
# Compressing a compact family through a sequential colimit

A compact family lies in a finite stage. Once each sufficiently high
attachment allows relative deformation into the preceding stage, so
does the full inclusion from the given stage to the colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Higher

open Cell.Sequential

variable {K : Type} [TopologicalSpace K] {A B : TopCat.{u}}

/-- Any map with domain `K` can be homotoped into the source of `i`,
relative to any subset already mapping into that source. -/
def Compresses (K : Type) [TopologicalSpace K] (i : A ⟶ B) : Prop :=
  ∀ (f : C(K, B)) (S : Set K), (∀ k ∈ S, f k ∈ Set.range i) →
    ∃ p : C(K, A), f.HomotopicRel (i.hom.comp p) S

private theorem exists_lift {i : A ⟶ B} (hi : IsClosedEmbedding i)
    (f : C(K, B)) (hf : Set.range f ⊆ Set.range i) :
    ∃ p : C(K, A), i.hom.comp p = f := by
  choose p hp using fun k ↦ hf (Set.mem_range_self (f := ⇑f) k)
  have h : Continuous p := by
    apply hi.isEmbedding.continuous_iff.mpr
    rw [show i ∘ p = f from funext hp]
    exact f.continuous
  exact ⟨⟨p, h⟩, ContinuousMap.ext hp⟩

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
  (hs : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n)))) {n : ℕ}
  (h : ∀ j, n ≤ j → Compresses K (F.map (homOfLE (Nat.le_succ j))))

include hc hs h in
private theorem compress_finite {j : ℕ} (hj : n ≤ j)
    (f : C(K, c.pt)) (hf : Set.range f ⊆ Set.range (c.ι.app j))
    (S : Set K) (hS : ∀ k ∈ S, f k ∈ Set.range (c.ι.app n)) :
    ∃ p : C(K, F.obj n), f.HomotopicRel ((c.ι.app n).hom.comp p) S := by
  induction hj generalizing f with
  | refl =>
    obtain ⟨p, rfl⟩ := exists_lift (ι_closed hc hs n) f hf
    exact ⟨p, ContinuousMap.HomotopicRel.refl _⟩
  | @step j hj ih =>
    obtain ⟨p, rfl⟩ := exists_lift (ι_closed hc hs (j + 1)) f hf
    have hp (k : K) (hk : k ∈ S) :
        p k ∈ Set.range (F.map (homOfLE (Nat.le_succ j))) := by
      obtain ⟨x, hx⟩ := range_mono c hj (hS k hk)
      exact ⟨x, ι_injective hc hs _ ((ι_map c (Nat.le_succ j) x).trans hx)⟩
    obtain ⟨q, ⟨H⟩⟩ := h j hj p S hp
    let g := (c.ι.app j).hom.comp q
    have hg : Set.range g ⊆ Set.range (c.ι.app j) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨q k, rfl⟩
    have e : (c.ι.app (j + 1)).hom.comp ((F.map (homOfLE (Nat.le_succ j))).hom.comp q) = g :=
      ContinuousMap.ext fun k ↦ ι_map c (Nat.le_succ j) (q k)
    let G := (H.compContinuousMap (c.ι.app (j + 1)).hom).cast rfl e
    have hS' (k : K) (hk : k ∈ S) : g k ∈ Set.range (c.ι.app n) := by
      rw [← G.apply_one k, ContinuousMap.HomotopyRel.eq_fst G 1 hk]
      exact hS k hk
    obtain ⟨u, hu⟩ := ih g hg hS'
    exact ⟨u, ContinuousMap.HomotopicRel.trans ⟨G⟩ hu⟩

include hc hs h in
/-- Relative compression for a sequential colimit of closed embeddings of
T₁ spaces. -/
theorem compress_sequential [CompactSpace K] [∀ j, T1Space (F.obj j)] :
    Compresses K (c.ι.app n) := by
  intro f S hS
  obtain ⟨j, hj⟩ := exists_stage hc hs (isCompact_range f.continuous)
  exact compress_finite hc hs h (le_max_left n j) f
    (hj.trans (range_mono c (le_max_right n j))) S hS

end EtaleHomotopy.Higher
