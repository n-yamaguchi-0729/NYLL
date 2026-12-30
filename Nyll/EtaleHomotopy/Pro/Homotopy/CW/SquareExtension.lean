/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Square
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Paste

/-!
# Extending endpoint-preserving squares across a simplex

A prescribed family of paths on the whole simplex, and homotopies
of its restriction relative to the two endpoints, determine compatible
data on three sides of a square and on the simplex boundary.
-/

@[expose] public section

noncomputable section

open Topology
open scoped unitInterval

namespace EtaleHomotopy.CW.Square

open Cell Subdivision

variable {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
  {i : A → B} {n : ℕ}

/-- Extend a family of squares given on the boundary with fixed values
on three sides of each square. -/
theorem extend (c : B ≃ₜ Simplex n) (hi : IsClosedEmbedding i)
    (hr : Set.range i = c ⁻¹' rim n) (f : C(B, C(I, Z))) (H : C(A, C(I × I, Z)))
    (h : ∀ a z, z ∈ wall → H a z = f (i a) z.2) :
    ∃ G : C(B, C(I × I, Z)), (∀ b z, z ∈ wall → G b z = f b z.2) ∧
      ∀ a, G (i a) = H a := by
  let P : C(B × (I × I), Simplex n × (I × I)) :=
    ⟨fun z ↦ (c z.1, z.2), by fun_prop⟩
  let q : C(B × (I × I), B) :=
    ⟨fun z ↦ c.symm (Collar.space (c z.1) (height z.2)), by
      exact c.symm.continuous.comp (Collar.continuous_space.comp
        ((c.continuous.comp continuous_fst).prodMk (continuous_height.comp continuous_snd)))⟩
  let t : C(B × (I × I), I × I) :=
    (⟨_, continuous_project (n := n)⟩ : C(Simplex n × (I × I), I × I)).comp P
  let g : C(B × (I × I), Z) := ⟨fun z ↦ f (q z) (t z).2, by fun_prop⟩
  have land (p : B × (I × I)) : t p ∈ wall ∨ q p ∈ Set.range i := by
    refine (lands (c p.1) p.2).imp_right fun hp ↦ ?_
    change c.symm _ ∈ Set.range i
    rw [hr, Set.mem_preimage, Homeomorph.apply_symm_apply]
    exact hp
  have agree (p : B × (I × I)) (hp : t p ∈ wall) (a : A) (e : q p = i a) :
      H a (t p) = g p := (h a _ hp).trans (congrArg (fun b ↦ f b (t p).2) e.symm)
  obtain ⟨G, hG, hG'⟩ := paste_over hi (closed_wall.preimage t.continuous) g H q t agree land
  have fix (b : B) (z : I × I) (hz : z ∈ wall ∨ c b ∈ rim n) :
      q (b, z) = b ∧ t (b, z) = z := by
    obtain ⟨e, e'⟩ := fixed (c b) z hz
    exact ⟨(congrArg c.symm e).trans (c.symm_apply_apply b), e'⟩
  refine ⟨G.curry, fun b z hz ↦ ?_, fun a ↦ ContinuousMap.ext fun z ↦ ?_⟩
  · obtain ⟨eq, et⟩ := fix b z (Or.inl hz)
    have he : t (b, z) ∈ wall := et.symm ▸ hz
    refine (hG (b, z) he).trans ?_
    change f (q (b, z)) (t (b, z)).2 = _
    rw [eq, et]
  · have ha : c (i a) ∈ rim n := by
      change i a ∈ c ⁻¹' rim n
      rw [← hr]
      exact Set.mem_range_self a
    obtain ⟨eq, et⟩ := fix (i a) z (Or.inr ha)
    exact (hG' _ a eq).trans (congrArg (H a) et)

end EtaleHomotopy.CW.Square
