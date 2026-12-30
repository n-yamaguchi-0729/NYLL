/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceHasValueMul

/-! # Dimension of sections with weighted matching conditions -/

public section

namespace AlgebraicCurve

theorem finrank_add_card_le_of_forall_exists_mem_riemannRochSpace_hasValue_mul
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveOver k F]
    {ι : Type*} [Fintype ι]
    (E₁ E₂ : Divisor k F)
    [FiniteDimensional k ↥(riemannRochSpace E₁)] [FiniteDimensional k ↥(riemannRochSpace E₂)]
    (v₁ v₂ : ι → Place k F) (t₁ t₂ : ι → F)
    (ht₁ : ∀ i, t₁ i ≠ 0 ∧ (v₁ i).ord (t₁ i) = E₁ (v₁ i))
    (ht₂ : ∀ i, t₂ i ≠ 0 ∧ (v₂ i).ord (t₂ i) = E₂ (v₂ i))
    (lam : ι → k)
    (hsurj : ∀ c : ι → k, ∃ p ∈ riemannRochSpace E₁, ∀ i, (v₁ i).HasValue (t₁ i * p) (c i))
    (T : Submodule k (F × F))
    (hT : ∀ p, p ∈ T ↔ p.1 ∈ riemannRochSpace E₁ ∧ p.2 ∈ riemannRochSpace E₂ ∧
      ∀ i, ∃ c : k, (v₁ i).HasValue (t₁ i * p.1) (lam i * c) ∧ (v₂ i).HasValue (t₂ i * p.2) c) :
    FiniteDimensional k ↥T ∧
      Module.finrank k ↥T + Fintype.card ι ≤
        Module.finrank k ↥(riemannRochSpace E₁) + Module.finrank k ↥(riemannRochSpace E₂) := by
  classical
  let ev₁ (i : ι) := LSpace.weightedEval (D := E₁) (v := v₁ i) (ht₁ i)
  let ev₂ (i : ι) := LSpace.weightedEval (D := E₂) (v := v₂ i) (ht₂ i)
  let δ : (LSpace E₁ × LSpace E₂) →ₗ[k] (ι → k) :=
    LinearMap.pi fun i => (ev₁ i).coprod (-(lam i • ev₂ i))
  have eq (x : LSpace E₁ × LSpace E₂) (i : ι) :
      δ x i = ev₁ i x.1 - lam i * ev₂ i x.2 := by
    rw [sub_eq_add_neg]
    rfl
  have full : LinearMap.range δ = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    obtain ⟨p, hp, image⟩ := hsurj c
    refine ⟨(⟨p, hp⟩, 0), funext fun i => ?_⟩
    rw [eq, map_zero, mul_zero, sub_zero]
    exact (LSpace.weightedValue (ht₁ i) ⟨p, hp⟩).unique (image i)
  let forget := (LSpace E₁).subtype.prodMap (LSpace E₂).subtype
  have matchSpace : T ≤ (LinearMap.ker δ).map forget := by
    intro z hz
    obtain ⟨left, right, matchAt⟩ := (hT z).mp hz
    let x : LSpace E₁ := ⟨z.1, left⟩
    let y : LSpace E₂ := ⟨z.2, right⟩
    refine ⟨(x, y), LinearMap.mem_ker.mpr (funext fun i => ?_), rfl⟩
    obtain ⟨c, hc, hd⟩ := matchAt i
    have l : ev₁ i x = lam i * c := (LSpace.weightedValue (ht₁ i) x).unique hc
    have r : ev₂ i y = c := (LSpace.weightedValue (ht₂ i) y).unique hd
    rw [eq, l, r, sub_self, Pi.zero_apply]
  have count := LinearMap.finrank_range_add_finrank_ker δ
  rw [full, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_prod] at count
  have le := (Submodule.finrank_mono matchSpace).trans (Submodule.finrank_map_le forget _)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion matchSpace)
    (Submodule.inclusion_injective _), ?_⟩
  exact (Nat.add_le_add_right le _).trans (by rw [Nat.add_comm]; exact count.le)

end AlgebraicCurve
