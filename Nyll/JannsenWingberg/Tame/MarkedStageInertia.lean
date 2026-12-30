/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.StageInertia
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Inertia in the specified marked tame quotient -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable (p : ℕ) [Fact p.Prime]
variable (J : OpenNormalSubgroup (Carrier p))

local notation "Δ" => Carrier p ⧸ (J : Subgroup (Carrier p))

/-- The actual inertia subgroup in a specified factorial quotient has order
prime to `p`; its cardinal reduces to `-1` in the coefficient field. -/
theorem exists_marked_stage_inertia_subgroup {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup (Carrier p)) = stageKernel p M m) :
    ∃ N : Subgroup Δ, N.Normal ∧ quotientProj J (tau p) ∈ N ∧
      Nat.card N = inertiaPeriod p M m ∧ (Nat.card N : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨I, hI, hτ, hcard⟩ := exists_stage_inertia_subgroup hp.one_lt hM m
  let j : Δ ≃* Stage p M m := QuotientGroup.quotientMulEquivOfEq hJ
  let N : Subgroup Δ := I.map j.symm.toMonoidHom
  have hN : N.Normal := Subgroup.Normal.map hI j.symm.toMonoidHom j.symm.surjective
  have hτN : quotientProj J (tau p) ∈ N := by
    refine Subgroup.mem_map.mpr ⟨stageProjection p M m (tau p), hτ, ?_⟩
    change j.symm (stageProjection p M m (tau p)) = quotientProj J (tau p)
    have hj : j (quotientProj J (tau p)) = stageProjection p M m (tau p) :=
      QuotientGroup.quotientMulEquivOfEq_mk hJ (tau p)
    rw [← hj, j.symm_apply_apply]
  have hcardN : Nat.card N = inertiaPeriod p M m :=
    (Nat.card_congr
      (I.equivMapOfInjective j.symm.toMonoidHom j.symm.injective).toEquiv).symm.trans hcard
  refine ⟨N, hN, hτN, hcardN, ?_⟩
  have hpow : 1 ≤ p ^ frobeniusPeriod M m := one_le_pow₀ hp.one_lt.le
  rw [hcardN, inertiaPeriod, Nat.cast_sub hpow, Nat.cast_pow, ZMod.natCast_self,
    zero_pow (Nat.ne_of_gt (frobeniusPeriod_pos hM m)), Nat.cast_one, zero_sub]

/-- The inverse cyclotomic character is nontrivial on this same inertia
subgroup when the actual marked inertia value has order `p - 1`. -/
theorem marked_inertia_inverse_character_nontrivial (hp : 2 < p)
    (N : Subgroup Δ) (hτ : quotientProj J (tau p) ∈ N)
    (χ : Δ →* (ZMod p)ˣ) (hχ : orderOf (χ (quotientProj J (tau p))) = p - 1) :
    ∃ n : N, (↑((χ n.val)⁻¹) : ZMod p) ≠ 1 := by
  refine ⟨⟨quotientProj J (tau p), hτ⟩, ?_⟩
  intro heq
  have hInv : (χ (quotientProj J (tau p)))⁻¹ = 1 := Units.ext heq
  have hOne : χ (quotientProj J (tau p)) = 1 := inv_eq_one.mp hInv
  rw [hOne, orderOf_one] at hχ
  omega

end JannsenWingberg.TamePresentation
