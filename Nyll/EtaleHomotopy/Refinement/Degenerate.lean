/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.MatchingMap

/-!
# A degenerate simplex is determined by its boundary

The statement holds for maps from an arbitrary test scheme, without a
separation hypothesis on the hypercover. It is the overlap condition for
prescribing degeneracies in the rigid refinement construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

open SimplexCategory

variable {X S : Scheme.{u}} (V : EtaleDiagram X allDegrees)

private theorem image_σ_of_same_boundary {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (x y : S ⟶ V.obj n trivial)
    (h : ∀ a : ⦋n⦌ ⟶ ⦋n + 1⦌,
      x ≫ V.map (a ≫ σ i) trivial trivial = y ≫ V.map (a ≫ σ j) trivial trivial) :
    ∃ z : S ⟶ V.obj n trivial,
      x ≫ V.map (σ i) trivial trivial = z ≫ V.map (σ j) trivial trivial := by
  rcases hij.eq_or_lt with rfl | hij
  · exact ⟨x, rfl⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
      ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 1), j'.succ = j :=
      ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have e := h (δ i.castSucc.castSucc)
    have ij := Fin.castSucc_lt_succ_iff.mp hij
    rw [δ_comp_σ_self, V.map_id, Category.comp_id,
      δ_comp_σ_of_le (Fin.castSucc_le_castSucc_iff.mpr ij),
      V.map_comp _ _ trivial trivial trivial] at e
    refine ⟨y ≫ V.map (δ i.castSucc) trivial trivial ≫ V.map (σ i) trivial trivial, ?_⟩
    rw [e, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← V.map_comp (σ i.castSucc) (σ j), ← V.map_comp (σ j.succ) (σ i), σ_comp_σ ij]

private theorem elementary_degenerate_ext_of_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (x y : S ⟶ V.obj n trivial)
    (h : ∀ a : ⦋n⦌ ⟶ ⦋n + 1⦌,
      x ≫ V.map (a ≫ σ i) trivial trivial = y ≫ V.map (a ≫ σ j) trivial trivial) :
    x ≫ V.map (σ i) trivial trivial = y ≫ V.map (σ j) trivial trivial := by
  obtain ⟨z, e⟩ := V.image_σ_of_same_boundary hij x y h
  have h' := h (δ j.castSucc)
  rw [V.map_comp _ _ trivial trivial trivial, ← Category.assoc, e, Category.assoc,
    ← V.map_comp, δ_comp_σ_self, V.map_id, Category.comp_id, Category.comp_id] at h'
  exact e.trans (congrArg (· ≫ V.map (σ j) trivial trivial) h')

private theorem elementary_degenerate_ext {n : ℕ} {i j : Fin (n + 1)}
    (x y : S ⟶ V.obj n trivial)
    (h : ∀ a : ⦋n⦌ ⟶ ⦋n + 1⦌,
      x ≫ V.map (a ≫ σ i) trivial trivial = y ≫ V.map (a ≫ σ j) trivial trivial) :
    x ≫ V.map (σ i) trivial trivial = y ≫ V.map (σ j) trivial trivial := by
  rcases le_total i j with e | e
  · exact V.elementary_degenerate_ext_of_le e x y h
  · exact (V.elementary_degenerate_ext_of_le e y x (fun a => (h a).symm)).symm

/-- Degenerate simplices of a full diagram with the same boundary coincide,
also over a non-reduced test scheme. -/
theorem degenerate_ext {m k n : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) (b : ⦋n⦌ ⟶ ⦋k⦌)
    (hm : m < n) (hk : k < n) (x : S ⟶ V.obj m trivial) (y : S ⟶ V.obj k trivial)
    (h : (x ≫ V.map a trivial trivial) ≫ V.comparison n trivial =
      (y ≫ V.map b trivial trivial) ≫ V.comparison n trivial) :
    x ≫ V.map a trivial trivial = y ≫ V.map b trivial trivial := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ n =>
    obtain ⟨i, a, rfl⟩ := eq_σ_comp_of_not_injective a
      (fun h => by
        have := mono_iff_injective.mpr h
        exact (Nat.not_le_of_gt hm (le_of_mono a)).elim)
    obtain ⟨j, b, rfl⟩ := eq_σ_comp_of_not_injective b
      (fun h => by
        have := mono_iff_injective.mpr h
        exact (Nat.not_le_of_gt hk (le_of_mono b)).elim)
    rw [V.map_comp _ _ trivial trivial trivial, V.map_comp (σ j) b trivial trivial trivial,
      ← Category.assoc, ← Category.assoc y] at h ⊢
    apply V.elementary_degenerate_ext
    intro c
    have e := congrArg (· ≫ (V.prior (n + 1) trivial).face c (Nat.lt_succ_self _)) h
    simp only [Category.assoc, V.comparison_face] at e
    rw [V.map_comp c (σ i) trivial trivial trivial, V.map_comp c (σ j) trivial trivial trivial]
    simp only [Category.assoc]
    exact e

end EtaleDiagram

end EtaleHomotopy
