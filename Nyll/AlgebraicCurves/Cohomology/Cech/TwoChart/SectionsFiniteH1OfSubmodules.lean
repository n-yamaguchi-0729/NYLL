/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsFiniteH1

/-! # Shift criterion for submodules of a common ring -/

public section

universe u v

namespace TwoChartCech.Sections

theorem finite_H1_ofSubmodules_of_forall_exists_pow_mul_mem
    {R : Type u} [CommRing R] {F : Type v} [CommRing F] [Algebra R F]
    (x y : F) (hxy : x * y = 1)
    (N0 N1 N01 : Submodule R F) (h0 : N0 ≤ N01) (h1 : N1 ≤ N01)
    (hx : ∀ m ∈ N0, x * m ∈ N0) (hy : ∀ m ∈ N1, y * m ∈ N1) (hy01 : ∀ m ∈ N01, y * m ∈ N01)
    (G0 : Finset F) (hG0 : (G0 : Set F) ⊆ N0)
    (hspan : (N0 : Set F) ⊆ Submodule.span ↥(Algebra.adjoin R ({x} : Set F)) (G0 : Set F))
    (hloc0 : ∀ z ∈ N01, ∃ k : ℕ, x ^ k * z ∈ N0) (hloc1 : ∀ z ∈ N01, ∃ k : ℕ, y ^ k * z ∈ N1) :
    Module.Finite R (TwoChartCech.Sections.ofSubmodules N0 N1 N01 h0 h1).H1 := by
  let X (m : N0) : N0 := ⟨x * m.val, hx _ m.property⟩
  have stable (P : Submodule R F) (step : ∀ m ∈ P, y * m ∈ P) (n : ℕ) (m : F) (hm : m ∈ P) :
      y ^ n * m ∈ P := by
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact step _ ih
  let Y (n : ℕ) := ((LinearMap.mulLeft R (y ^ n)).comp N01.subtype).codRestrict
    N01 (fun m => stable N01 hy01 n _ m.property)
  have inv : y * x = 1 := (mul_comm _ _).trans hxy
  refine finite_H1_of_shift (ofSubmodules N0 N1 N01 h0 h1) X Y ?_ ?_ ?_ ?_
    (fun i : G0 => ⟨i.val, hG0 i.property⟩) ?_
  · intro m
    exact Subtype.ext (show y ^ 0 * m.val = m.val by rw [pow_zero, one_mul])
  · intro n a
    apply Subtype.ext
    change y ^ (n + 1) * (x * a.val) = y ^ n * a.val
    rw [pow_succ, mul_assoc, ← mul_assoc y x, inv, one_mul]
  · intro m
    obtain ⟨k, hk⟩ := hloc0 m.val m.property
    refine ⟨k, ⟨_, hk⟩, Subtype.ext ?_⟩
    change y ^ k * (x ^ k * m.val) = m.val
    rw [← mul_assoc, ← mul_pow, inv, one_pow, one_mul]
  · intro m
    obtain ⟨n, hn⟩ := hloc1 m.val m.property
    refine ⟨n, fun k hk => ⟨⟨y ^ k * m.val, ?_⟩, rfl⟩⟩
    have mem := stable N1 hy (k - n) _ hn
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk] at mem
  · intro P mem step
    have closed : ∀ z ∈ P.map N0.subtype, x • z ∈ P.map N0.subtype := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨X a, step a ha, rfl⟩
    have contains : (G0 : Set F) ⊆ P.map N0.subtype :=
      fun z hz => ⟨⟨z, hG0 hz⟩, mem ⟨z, hz⟩, rfl⟩
    apply eq_top_iff.mpr
    intro m _
    obtain ⟨a, ha, eq⟩ := span_le_of_stable x _ closed contains m.val (hspan m.property)
    exact (show a = m from Subtype.ext eq) ▸ ha

end TwoChartCech.Sections
