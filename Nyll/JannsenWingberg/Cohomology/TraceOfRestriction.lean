/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # An exact restriction image makes the trace injective on the character quotient -/

public section

namespace JannsenWingberg

variable {R : Type*} [Ring R]
  {A : Type*} [AddCommGroup A] [Module R A]
  {B : Type*} [AddCommGroup B] [Module R B]
  {V : Type*} [AddCommGroup V] [Module R V]
  {W : Type*} [AddCommGroup W] [Module R W]

/-- If relator evaluation embeds the kernel characters into the finite profiles and the
evaluated restrictions fill the trace kernel, the trace descends to an injective map on the
quotient by restrictions. This applies with the model character operator as the evaluated
restriction map. -/
theorem exists_injective_trace_on_restriction_quotient (r : A →ₗ[R] B) (i : B →ₗ[R] V)
    (w : V →ₗ[R] W) (hi : Function.Injective i)
    (hr : LinearMap.range (i.comp r) = LinearMap.ker w) :
    ∃ μ : (B ⧸ LinearMap.range r) →ₗ[R] W,
      μ.comp (LinearMap.range r).mkQ = w.comp i ∧ Function.Injective μ := by
  have hker : LinearMap.range r = LinearMap.ker (w.comp i) := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      have ha : (i.comp r) a ∈ LinearMap.range (i.comp r) := LinearMap.mem_range_self _ _
      rw [hr] at ha
      exact ha
    · intro b hb
      have hb' : i b ∈ LinearMap.ker w := hb
      rw [← hr] at hb'
      obtain ⟨a, ha⟩ := hb'
      exact ⟨a, hi ha⟩
  let μ := (LinearMap.range r).liftQ (w.comp i) hker.le
  refine ⟨μ, Submodule.liftQ_mkQ _ _ _, (injective_iff_map_eq_zero μ).2 ?_⟩
  intro y hy
  obtain ⟨b, rfl⟩ := (LinearMap.range r).mkQ_surjective y
  change (w.comp i) b = 0 at hy
  have hb : b ∈ LinearMap.ker (w.comp i) := hy
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range r)).mpr (hker.symm ▸ hb)

/-- For the dimension bound it suffices that every trace-zero profile occur as a restriction.
Any two quotient classes are then proportional. -/
theorem finrank_restriction_quotient_le_one {K : Type*} [Field K]
    {A' : Type*} [AddCommGroup A'] [Module K A']
    {B' : Type*} [AddCommGroup B'] [Module K B']
    {V' : Type*} [AddCommGroup V'] [Module K V']
    (r : A' →ₗ[K] B') (i : B' →ₗ[K] V') (w : V' →ₗ[K] K)
    (hi : Function.Injective i) (hr : LinearMap.ker w ≤ LinearMap.range (i.comp r)) :
    Module.finrank K (B' ⧸ LinearMap.range r) ≤ 1 := by
  classical
  let q := (LinearMap.range r).mkQ
  have hzero (b : B') (hb : w (i b) = 0) : q b = 0 := by
    have hmem : i b ∈ LinearMap.range (i.comp r) := hr hb
    obtain ⟨a, ha⟩ := hmem
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range r)).mpr ⟨a, hi ha⟩
  by_cases he : ∃ b : B', w (i b) ≠ 0
  · obtain ⟨b, hb⟩ := he
    apply finrank_le_one (q b)
    intro y
    obtain ⟨v, rfl⟩ := (LinearMap.range r).mkQ_surjective y
    let c := w (i v) / w (i b)
    have hv : w (i (c • b - v)) = 0 := by
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hb, sub_self]
    have hq := hzero (c • b - v) hv
    rw [map_sub, map_smul, sub_eq_zero] at hq
    exact ⟨c, hq⟩
  · apply finrank_le_one (0 : B' ⧸ LinearMap.range r)
    intro y
    obtain ⟨v, rfl⟩ := (LinearMap.range r).mkQ_surjective y
    have hv : w (i v) = 0 := not_ne_iff.mp (fun hn => he ⟨v, hn⟩)
    exact ⟨0, (zero_smul K 0).trans (hzero v hv).symm⟩

end JannsenWingberg
