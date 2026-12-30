/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Paste
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Collar

/-!
# Extending a deformation over a single simplex

Suppose compact subsets can be deformed into a given subspace through
maps of pairs. Applying such a deformation after the collar projection
extends a prescribed deformation of the boundary, relative to all the
prescribed maps at all times.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace EtaleHomotopy.CW

open Cell

variable {Z : TopCat.{u}} {S : Set Z}

/-- Each compact subset admits a deformation into `S` preserving `S`
setwise through the whole deformation. -/
def Compressible {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ D : C(X, C(I, X)), (∀ x, D x 0 = x) ∧
    (∀ x ∈ K, D x 1 ∈ S) ∧ ∀ x ∈ S, ∀ t, D x t ∈ S

private theorem simplex_extend {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {i : A → B} {n : ℕ} (c : B ≃ₜ Subdivision.Simplex n) (hi : Topology.IsClosedEmbedding i)
    (hr : Set.range i = c ⁻¹' rim n) (hS : Compressible S)
    (f : C(B, Z)) (H : C(A, C(I, Z)))
    (h : ∀ a, H a 0 = f (i a)) (hH : ∀ a, H a 1 ∈ S) :
    ∃ G : C(B, C(I, Z)), (∀ x, G x 0 = f x) ∧
      (∀ a, G (i a) = H a) ∧ ∀ x, G x 1 ∈ S := by
  have mem_side (x : Subdivision.Simplex n) (hx : x ∈ rim n) :
      c.symm x ∈ Set.range i := by
    rw [hr, Set.mem_preimage, Homeomorph.apply_symm_apply]
    exact hx
  let P : C(B × I, Subdivision.Simplex n × I) :=
    ⟨fun z ↦ (c z.1, z.2), by fun_prop⟩
  let q : C(B × I, B) :=
    c.symm.toContinuousMap.comp ((⟨_, Collar.continuous_space (n := n)⟩ :
      C(Subdivision.Simplex n × I, Subdivision.Simplex n)).comp P)
  let t : C(B × I, I) :=
    (⟨_, Collar.continuous_time (n := n)⟩ : C(Subdivision.Simplex n × I, I)).comp P
  let d : C(B × I, I) :=
    (⟨_, Collar.continuous_progress (n := n)⟩ : C(Subdivision.Simplex n × I, I)).comp P
  have hqt (z : B × I) : t z = 0 ∨ q z ∈ Set.range i :=
    (Collar.lands (c z.1) z.2).imp_right (mem_side _)
  obtain ⟨g, hg, hg'⟩ := paste hi f H h q t hqt
  have : CompactSpace (B) := c.symm.compactSpace
  obtain ⟨D, hD, hend, hstay⟩ := hS _ (isCompact_range g.continuous)
  let G : C(B × I, Z) := ⟨fun z ↦ D (g z) (d z), by fun_prop⟩
  have fix (x : B) (s : I) (hs : s = 0 ∨ c x ∈ rim n) :
      G (x, s) = g (x, s) ∧ t (x, s) = s ∧ q (x, s) = x := by
    obtain ⟨e, e', e''⟩ := Collar.fixed (c x) s hs
    refine ⟨?_, e', ?_⟩
    · exact (congrArg (D (g (x, s))) e'').trans (hD _)
    · exact (congrArg c.symm e).trans (c.symm_apply_apply x)
  refine ⟨G.curry, fun x ↦ ?_, fun a ↦ ContinuousMap.ext fun s ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e, e', e''⟩ := fix x 0 (Or.inl rfl)
    exact e.trans ((hg _ e').trans (congrArg f e''))
  · have ha : c (i a) ∈ rim n := by
      change i a ∈ c ⁻¹' rim n
      rw [← hr]
      exact Set.mem_range_self a
    obtain ⟨e, e', e''⟩ := fix (i a) s (Or.inr ha)
    exact e.trans ((hg' _ a e'').trans (congrArg (H a) e'))
  · change D (g (x, 1)) (d (x, 1)) ∈ S
    rcases Collar.top (c x) with e | ⟨e, e'⟩
    · rw [show d (x, 1) = 1 from e]
      exact hend _ (Set.mem_range_self _)
    · apply hstay
      obtain ⟨a, ha⟩ := mem_side _ e'
      change i a = q (x, 1) at ha
      rw [hg' _ a ha.symm, show t (x, 1) = 1 from e]
      exact hH a

/-- Extend a boundary homotopy into `S` across the entire simplex. -/
theorem boundary_extend (hS : Compressible S) (n : ℕ)
    (f : C(ambient.{u} n, Z)) (H : C(shell.{u} n, C(I, Z)))
    (h : ∀ a, H a 0 = f (inclusion n a)) (hH : ∀ a, H a 1 ∈ S) :
    ∃ G : C(ambient.{u} n, C(I, Z)), (∀ x, G x 0 = f x) ∧
      (∀ a, G (inclusion n a) = H a) ∧ ∀ x, G x 1 ∈ S :=
  simplex_extend (coords n) (inclusion_closed n) (range_inclusion n) hS f H h hH

end EtaleHomotopy.CW
