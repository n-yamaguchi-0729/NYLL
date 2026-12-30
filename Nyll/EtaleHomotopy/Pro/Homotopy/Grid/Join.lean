/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Weights
public import Mathlib.Order.Sum.Order

/-!
# Joining two ordered probability distributions

All vertices of the first distribution precede those of the second.
A map of the second family need only be monotone on its support.
-/

@[expose] public section

noncomputable section

open Convexity
open scoped unitInterval

namespace EtaleHomotopy.Grid

variable {A B C D : Type}

/-- First block of an ordered sum. -/
def left : A → A ⊕ₗ B := toLex ∘ Sum.inl

/-- Second block of an ordered sum. -/
def right : B → A ⊕ₗ B := toLex ∘ Sum.inr

/-- Concatenate two maps of ordered sets. -/
def combine (f : A → C) (g : B → D) : A ⊕ₗ B → C ⊕ₗ D :=
  toLex ∘ Sum.map f g ∘ ofLex

/-- The ordered join puts masses `1-t` and `t` on the respective blocks. -/
def joinWeights (w : StdSimplex ℝ A) (v : StdSimplex ℝ B) (t : I) :
    StdSimplex ℝ (A ⊕ₗ B) :=
  convexCombPair (1 - t.val) t.val (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel _ _) (StdSimplex.map left w) (StdSimplex.map right v)

variable (w : StdSimplex ℝ A) (v : StdSimplex ℝ B) (t : I)

theorem joinWeights_zero : joinWeights w v 0 = StdSimplex.map left w := by
  apply StdSimplex.ext
  rw [joinWeights, StdSimplex.weights_convexCombPair, Set.Icc.coe_zero,
    sub_zero, one_smul, zero_smul, add_zero]

theorem joinWeights_one : joinWeights w v 1 = StdSimplex.map right v := by
  apply StdSimplex.ext
  rw [joinWeights, StdSimplex.weights_convexCombPair, Set.Icc.coe_one,
    sub_self, zero_smul, one_smul, zero_add]

theorem joinWeights_right (b : B) : (joinWeights w v t).weights (right b) =
    t.val * v.weights b := by
  have h : right b ∉ Set.range (left : A → A ⊕ₗ B) := by
    rintro ⟨_, h⟩
    cases toLex.injective h
  have hi : Function.Injective (right : B → A ⊕ₗ B) :=
    toLex.injective.comp Sum.inr_injective
  rw [joinWeights, StdSimplex.weights_convexCombPair, add_apply,
    smul_apply, smul_apply, StdSimplex.weights_map, StdSimplex.weights_map,
    Finsupp.mapDomain_of_notMem_range _ _ h, Finsupp.mapDomain_apply_of_injective hi,
    smul_zero, zero_add, smul_eq_mul]

theorem joinWeights_map (f : A → C) (g : B → D) :
    StdSimplex.map (combine f g) (joinWeights w v t) =
      joinWeights (StdSimplex.map f w) (StdSimplex.map g v) t := by
  have hf : IsAffineMap ℝ (StdSimplex.map (R := ℝ) (combine f g)) :=
    (StdSimplex.affineMap (R := ℝ) (combine f g)).isAffineMap
  unfold joinWeights
  rw [hf.map_convexCombPair, ← StdSimplex.map_comp, ← StdSimplex.map_comp,
    ← StdSimplex.map_comp, ← StdSimplex.map_comp]
  rfl

@[fun_prop]
theorem continuous_joinWeights [Finite A] [Finite B] {K : Type*} [TopologicalSpace K]
    {x : K → StdSimplex ℝ A} {y : K → StdSimplex ℝ B} {z : K → I}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun k ↦ joinWeights (x k) (y k) (z k) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ ?_
  change Continuous fun k ↦ (joinWeights (x k) (y k) (z k)).weights i
  simp only [joinWeights, StdSimplex.weights_convexCombPair, add_apply,
    smul_apply, smul_eq_mul]
  fun_prop

variable [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]

theorem left_mono : Monotone (left : A → A ⊕ₗ B) :=
  fun _ _ h ↦ Sum.Lex.inl_le_inl_iff.mpr h

theorem right_mono : Monotone (right : B → A ⊕ₗ B) :=
  fun _ _ h ↦ Sum.Lex.inr_le_inr_iff.mpr h

theorem combine_mono_on {f : A → C} {g : B → D}
    (hf : Monotone f) (hg : MonotoneOn g {i | v.weights i ≠ 0}) :
    MonotoneOn (combine f g) {i | (joinWeights w v t).weights i ≠ 0} := by
  have h : ∀ b : B, (joinWeights w v t).weights (right b) ≠ 0 → v.weights b ≠ 0 :=
    fun b hb e ↦ hb (by rw [joinWeights_right, e, mul_zero])
  intro i hi j hj hij
  obtain ⟨a, rfl⟩ := (@toLex (A ⊕ B)).surjective i
  obtain ⟨b, rfl⟩ := (@toLex (A ⊕ B)).surjective j
  cases a with
  | inl a =>
    cases b with
    | inl b => exact left_mono (hf (Sum.Lex.inl_le_inl_iff.mp hij))
    | inr b => exact Sum.Lex.inl_le_inr _ _
  | inr a =>
    cases b with
    | inl b => exact (Sum.Lex.not_inr_le_inl hij).elim
    | inr b => exact right_mono (hg (h a hi) (h b hj) (Sum.Lex.inr_le_inr_iff.mp hij))

end EtaleHomotopy.Grid
