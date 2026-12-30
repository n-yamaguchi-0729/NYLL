/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.MulMemLSpaceNsmulSuccReflects
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.EllNsmulEqCardFlagAdaptedBasisAt

/-! # Extending a weighted family by one pole level

Separate the original generators from the positive powers of the parameter.
Multiplication reflects the preceding level, so these two spans remain
disjoint after the shift. Complete their sum inside the next level, and
use the weighted index count to check independence at every level.
-/

public section

namespace AlgebraicCurve

open Submodule Module
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_nsmul_eq_card_of_flagAdaptedBasisAt.PDAux2Fae

private theorem split_rank {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    {A B : Submodule K F} [FiniteDimensional K A] [FiniteDimensional K B]
    (h : Disjoint A B) : finrank K ↥(A ⊔ B) = finrank K A + finrank K B := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A B
  rwa [disjoint_iff.mp h, finrank_bot, add_zero] at eq

private theorem no_constant_shift {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x g : F} (hx : Transcendental K x) (dim : ell (0 : Divisor K F) = 1)
    (hg : g ∈ LSpace (0 : Divisor K F)) (prod : x * g ∈ LSpace (0 : Divisor K F)) :
    x * g = 0 := by
  have : Module.Finite K (LSpace (0 : Divisor K F)) :=
    Module.finite_of_finrank_pos (show 0 < ell (0 : Divisor K F) by omega)
  have eq : LinearMap.range (Algebra.linearMap K F) = LSpace (0 : Divisor K F) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a, rfl⟩
      exact algebraMap_mem_lSpace_zero _
    · have rank := (LinearEquiv.ofInjective (Algebra.linearMap K F)
        (algebraMap K F).injective).finrank_eq
      rw [finrank_self] at rank
      exact (dim.trans rank).le
  rw [← eq] at hg prod
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := prod
  by_cases nz : g = 0
  · rw [nz, mul_zero]
  have rel : algebraMap K F (b / a) = x := by
    rw [map_div₀, show algebraMap K F b = x * g from hb, show algebraMap K F a = g from ha,
      mul_div_cancel_right₀ _ nz]
  exact (hx (rel ▸ isAlgebraic_algebraMap (b / a))).elim

theorem exists_flagAdaptedBasisAt_lSpace_nsmul_poleDivisor_succ
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (hell0 : ell (0 : Divisor K F) = 1) (M₁ : ℕ)
    {d' : ℕ} (y : Fin d' → F) (e : Fin d' → ℕ)
    (hle : ∀ σ, e σ ≤ M₁) (hy : ∀ σ, y σ ∈ LSpace ((e σ) • D))
    (hspan : ∀ M ≤ M₁, (LSpace (M • D) : Submodule K F)
      ≤ Submodule.span K {z | ∃ σ j, j + e σ ≤ M ∧ z = x ^ j * y σ})
    (hLI : ∀ M ≤ M₁, LinearIndependent K
      (fun p : {p : Fin d' × ℕ // p.2 + e p.1 ≤ M} => x ^ p.val.2 * y p.val.1)) :
    ∃ (d'' : ℕ) (y' : Fin d'' → F) (e' : Fin d'' → ℕ),
      (∀ σ, e' σ ≤ M₁ + 1) ∧
      (∀ σ, y' σ ∈ LSpace ((e' σ) • D)) ∧
      (∀ M ≤ M₁ + 1, (LSpace (M • D) : Submodule K F)
        ≤ Submodule.span K {z | ∃ σ j, j + e' σ ≤ M ∧ z = x ^ j * y' σ}) ∧
      (∀ M ≤ M₁ + 1, LinearIndependent K
        (fun p : {p : Fin d'' × ℕ // p.2 + e' p.1 ≤ M} => x ^ p.val.2 * y' p.val.1)) := by
  classical
  let V (n : ℕ) := LSpace (n • D)
  have effective : 0 ≤ D := fun v => (hD v).symm ▸ le_max_left _ _
  have mono : Monotone V := fun _ _ h => lSpace_mono (nsmul_le_nsmul_left effective h)
  let I := {p : Fin d' × ℕ // p.2 + e p.1 ≤ M₁}
  let b (p : I) := x ^ p.val.2 * y p.val.1
  have free : LinearIndependent K b := hLI _ le_rfl
  let head (i) : I := ⟨(i, 0), by simp only [zero_add]; exact hle i⟩
  have leading : LinearIndependent K y := by
    have eq : b ∘ head = y := funext fun i => by
      simp only [Function.comp_apply, head, b, pow_zero, one_mul]
    rw [← eq]
    exact free.comp head (fun _ _ h => congrArg (fun p : I => p.val.1) h)
  let A := span K (Set.range y)
  let T := LinearMap.mulLeft K x
  let B := (V M₁).map T
  have inA : A ≤ V M₁ := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mono (hle i) (hy i)
  have separated : Disjoint A B := by
    apply Submodule.disjoint_def.mpr
    rintro _ ha ⟨g, hg, rfl⟩
    have gx : x * g ∈ V M₁ := inA ha
    rcases Nat.eq_zero_or_pos M₁ with h | h
    · change g ∈ LSpace (M₁ • D) at hg
      change x * g ∈ LSpace (M₁ • D) at gx
      rw [h, zero_smul] at hg gx
      exact no_constant_shift hx hell0 hg gx
    let positive := {p : I | p.val.2 ≠ 0}
    have dis : Disjoint (Set.range head) positive := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨i, rfl⟩ hi
      exact hi rfl
    have incl : A ≤ span K (b '' Set.range head) := by
      apply span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by simp only [head, b, pow_zero, one_mul]⟩
    apply Submodule.disjoint_def.mp (free.disjoint_span_image dis) _ (incl ha)
    have prev := (mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD (M₁ - 1)).2
    rw [Nat.sub_add_cancel h] at prev
    have shifted : (V (M₁ - 1)).map T ≤ span K (b '' positive) := by
      apply (Submodule.map_mono (hspan (M₁ - 1) (Nat.sub_le _ _))).trans
      rw [Submodule.map_span]
      apply span_mono
      rintro _ ⟨_, ⟨i, j, size, rfl⟩, rfl⟩
      refine ⟨⟨(i, j + 1), by change j + 1 + e i ≤ M₁; omega⟩, Nat.succ_ne_zero j, ?_⟩
      change x ^ (j + 1) * y i = x * (x ^ j * y i)
      rw [pow_succ', mul_assoc]
    exact shifted ⟨g, prev g hg gx, rfl⟩
  let W := A ⊔ B
  have inside : W ≤ V (M₁ + 1) := by
    refine sup_le (inA.trans (mono (Nat.le_succ _))) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD M₁).1 g hg
  obtain ⟨U, compl⟩ := Submodule.exists_isCompl W
  let C := U ⊓ V (M₁ + 1)
  have join : W ⊔ C = V (M₁ + 1) := by
    unfold C
    rw [← sup_inf_assoc_of_le U inside, compl.sup_eq_top, top_inf_eq]
  have : FiniteDimensional K (V M₁) := hFD _
  have : FiniteDimensional K (V (M₁ + 1)) := hFD _
  have : FiniteDimensional K A := Submodule.finiteDimensional_of_le inA
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le inside
  have : FiniteDimensional K C :=
    Submodule.finiteDimensional_of_le (show C ≤ V (M₁ + 1) from inf_le_right)
  have nz := fun h : x = 0 => hx (h ▸ isAlgebraic_zero)
  let shift := Submodule.equivMapOfInjective T (fun _ _ h => mul_left_cancel₀ nz h) (V M₁)
  have : FiniteDimensional K B := shift.finiteDimensional
  let r := finrank K C
  have dim : ell ((M₁ + 1) • D) = d' + ell (M₁ • D) + r := by
    have size := split_rank (show Disjoint W C from compl.disjoint.mono_right inf_le_left)
    rw [join] at size
    have rankA : finrank K A = d' := (finrank_span_eq_card leading).trans (Fintype.card_fin _)
    exact size.trans (by rw [show finrank K W = _ from split_rank separated, rankA,
      ← shift.finrank_eq])
  let c := Module.finBasis K C
  let indices : Fin d' ⊕ Fin r ≃ Fin (d' + r) := finSumFinEquiv
  let z := Sum.elim y (fun i => (c i).val) ∘ indices.symm
  let w := Sum.elim e (fun _ : Fin r => M₁ + 1) ∘ indices.symm
  have old (i) : z (indices (.inl i)) = y i ∧ w (indices (.inl i)) = e i := by
    simp only [z, w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, and_self]
  have added (i) : z (indices (.inr i)) = (c i).val ∧ w (indices (.inr i)) = M₁ + 1 := by
    simp only [z, w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, and_self]
  let family (m : ℕ) := {g | ∃ i j, j + w i ≤ m ∧ g = x ^ j * z i}
  have spans (m) (hm : m ≤ M₁ + 1) : V m ≤ span K (family m) := by
    have retain {a : ℕ} (ha : a ≤ M₁) (lo : a ≤ m) : V a ≤ span K (family m) := by
      refine (hspan a ha).trans (span_mono ?_)
      rintro _ ⟨i, j, size, rfl⟩
      exact ⟨indices (.inl i), j, by rw [(old i).2]; exact size.trans lo,
        by rw [(old i).1]⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | lower
    · rw [← join]
      refine sup_le (sup_le (inA.trans (retain le_rfl (Nat.le_succ _))) ?_) ?_
      · apply (Submodule.map_mono (hspan M₁ le_rfl)).trans
        rw [Submodule.map_span]
        apply span_mono
        rintro _ ⟨_, ⟨i, j, size, rfl⟩, rfl⟩
        exact ⟨indices (.inl i), j + 1, by rw [(old i).2]; omega, by
          rw [(old i).1, pow_succ', mul_assoc]; rfl⟩
      · intro g hg
        let a : C := ⟨g, hg⟩
        have mem : C.subtype (∑ i, c.repr a i • c i) ∈ span K (family (M₁ + 1)) := by
          rw [map_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (subset_span ⟨indices (.inr i), 0,
            by rw [(added i).2, zero_add], by rw [pow_zero, one_mul, (added i).1]; rfl⟩)
        rw [c.sum_repr] at mem
        exact mem
    · exact retain (Nat.le_of_lt_succ lower) le_rfl
  refine ⟨d' + r, z, w, ?_, ?_, spans, ?_⟩
  · intro i
    obtain ⟨j | j, rfl⟩ := indices.surjective i
    · rw [(old j).2]; exact (hle j).trans (Nat.le_succ _)
    · rw [(added j).2]
  · intro i
    obtain ⟨j | j, rfl⟩ := indices.surjective i
    · rw [(old j).1, (old j).2]; exact hy j
    · rw [(added j).1, (added j).2]; exact (c j).property.2
  · intro m hm
    have := hFD m
    let J := {p : Fin (d' + r) × ℕ // p.2 + w p.1 ≤ m}
    let v (p : J) := x ^ p.val.2 * z p.val.1
    let : Fintype J := fintypeIdx w m
    have count : Fintype.card J = ell (m • D) := by
      rw [card_idx, Finset.sum_filter, ← Equiv.sum_comp indices, Fintype.sum_sum_type]
      simp only [(fun i => (old i).2), (fun i => (added i).2)]
      rcases Nat.eq_or_lt_of_le hm with rfl | lt
      · have step (i) : (if e i ≤ M₁ + 1 then M₁ + 1 + 1 - e i else 0) =
            1 + (if e i ≤ M₁ then M₁ + 1 - e i else 0) := by
          have := hle i
          split_ifs <;> omega
        have prior := ell_nsmul_eq_card_of_flagAdaptedBasisAt x D hD y e hy M₁
          (hspan _ le_rfl) free
        rw [Finset.sum_filter] at prior
        rw [dim, prior]
        simp only [step, le_refl, ite_true, Nat.add_sub_cancel_left, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      · rw [ell_nsmul_eq_card_of_flagAdaptedBasisAt x D hD y e hy m
          (hspan _ (Nat.le_of_lt_succ lt)) (hLI _ (Nat.le_of_lt_succ lt)), Finset.sum_filter]
        simp only [ite_eq_right (not_le.mpr lt), Finset.sum_const_zero, add_zero]
    have incl : V m ≤ span K (Set.range v) := by
      refine (spans m hm).trans (span_mono ?_)
      rintro _ ⟨i, j, h, rfl⟩
      exact ⟨⟨(i, j), h⟩, rfl⟩
    have : FiniteDimensional K (span K (Set.range v)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range v)
    change LinearIndependent K v
    exact linearIndependent_iff_card_le_finrank_span.mpr
      (count.le.trans (Submodule.finrank_mono incl))

end AlgebraicCurve
