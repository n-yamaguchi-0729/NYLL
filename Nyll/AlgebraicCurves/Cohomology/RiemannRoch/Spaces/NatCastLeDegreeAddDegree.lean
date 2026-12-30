/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Dimension of a system of pairs with matching values

Apply rank-nullity on the coefficient space. Relations on the second
component have a first component that vanishes at every marked place.
-/

public section

namespace AlgebraicCurve

theorem natCast_le_degree_add_degree_of_linearIndependent_of_mem_riemannRochSpace_of_hasValue
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hdeg : ∀ v : Place k F, v.deg = 1)
    (hfin : ∀ D : Divisor k F, FiniteDimensional k ↥(LSpace D))
    (hRR : ∀ D : Divisor k F, 2 * (genusFF k F : ℤ) - 1 ≤ D.degree → (ell D : ℤ) = D.degree + 1 -
      genusFF k F)
    (W : Finset (Place k F)) (NP : Set (Place k F × Place k F))
    (hNP : ∀ w ∈ W, ∃ v' : Place k F, (w, v') ∈ NP)
    (D₁ D₂ : Divisor k F) (hD₁ : ∀ w ∈ W, D₁ w = 0)
    (hdeg₁ : 2 * (genusFF k F : ℤ) - 1 + W.card ≤ D₁.degree)
    (hdeg₂ : 2 * (genusFF k F : ℤ) - 1 ≤ D₂.degree)
    {m : ℕ} (x : Fin m → F × F)
    (hx₁ : ∀ a, ∀ v : Place k F, (x a).1 = 0 ∨ -D₁ v ≤ v.ord (x a).1)
    (hx₂ : ∀ a, ∀ v : Place k F, (x a).2 = 0 ∨ -D₂ v ≤ v.ord (x a).2)
    (hxNP : ∀ a, ∀ nd ∈ NP, ∃ c : k, nd.1.HasValue (x a).1 c ∧ nd.2.HasValue (x a).2 c)
    (hli : LinearIndependent k x) :
    (m : ℤ) ≤ D₁.degree + D₂.degree + 2 - 2 * (genusFF k F : ℤ) - W.card := by
  classical
  let A := Fintype.linearCombination k (fun i => (x i).1)
  let B := Fintype.linearCombination k (fun i => (x i).2)
  let Z : Divisor k F := ∑ w ∈ W, Finsupp.single w 1
  have dz : (D₁ - Z).degree = D₁.degree - W.card := by
    simp only [Z, map_sub, map_sum, Divisor.degree_single, hdeg, Nat.cast_one,
      mul_one, Finset.sum_const, nsmul_eq_mul]
  have second : LinearMap.range B ≤ LSpace D₂ := by
    rintro _ ⟨t, rfl⟩
    simp only [B, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ =>
      (LSpace D₂).smul_mem (t i) (mem_riemannRochSpace_iff.mpr (hx₂ i))
  have first (t : LinearMap.ker B) : A t.val ∈ LSpace (D₁ - Z) := by
    have mem : A t.val ∈ LSpace D₁ := by
      simp only [A, Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ =>
        (LSpace D₁).smul_mem (t.val i) (mem_riemannRochSpace_iff.mpr (hx₁ i))
    apply mem_riemannRochSpace_iff.mpr
    intro w
    rw [sub_apply]
    by_cases hw : w ∈ W
    · obtain ⟨p, edge⟩ := hNP w hw
      choose c left right using fun i => hxNP i (w, p) edge
      have shared : p.HasValue (B t.val) (∑ i, t.val i * c i) :=
        by
          simp only [B, Fintype.linearCombination_apply]
          exact Place.HasValue.sum Finset.univ fun i _ => (right i).smul (t.val i)
      have value : w.HasValue (A t.val) (∑ i, t.val i * c i) :=
        by
          simp only [A, Fintype.linearCombination_apply]
          exact Place.HasValue.sum Finset.univ fun i _ => (left i).smul (t.val i)
      rw [LinearMap.mem_ker.mp t.property] at shared
      rw [shared.unique p.hasValue_zero] at value
      have zero := ((w.hasValue_iff_mem_and_eq_or_ord_sub_pos _ _).mp value).2
      rw [map_zero, sub_zero] at zero
      simp only [Z, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
        ite_eq_left hw, hD₁ w hw]
      exact zero.imp_right (by omega)
    · simp only [Z, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq,
        ite_eq_right hw, sub_zero]
      exact mem_riemannRochSpace_iff.mp mem w
  let embedding := (A.comp (LinearMap.ker B).subtype).codRestrict (LSpace (D₁ - Z)) first
  have mono : Function.Injective embedding := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro t h
    apply Subtype.ext
    apply funext
    apply Fintype.linearIndependent_iff.mp hli t.val
    apply Prod.ext
    · change LinearMap.fst k F F (∑ i, t.val i • x i) = 0
      rw [map_sum]
      simp only [map_smul]
      exact congrArg Subtype.val h
    · change LinearMap.snd k F F (∑ i, t.val i • x i) = 0
      rw [map_sum]
      simp only [map_smul]
      exact LinearMap.mem_ker.mp t.property
  have : FiniteDimensional k (LSpace D₂) := hfin _
  have : FiniteDimensional k (LSpace (D₁ - Z)) := hfin _
  have bound : m ≤ ell D₂ + ell (D₁ - Z) := by
    have rank := LinearMap.finrank_range_add_finrank_ker B
    rw [Module.finrank_pi, Fintype.card_fin] at rank
    exact rank.ge.trans (add_le_add (Submodule.finrank_mono second)
      (LinearMap.finrank_le_finrank_of_injective mono))
  have one := hRR (D₁ - Z) (by omega)
  have two := hRR D₂ hdeg₂
  omega

end AlgebraicCurve
