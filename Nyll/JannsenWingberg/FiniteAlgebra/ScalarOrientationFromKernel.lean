/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-! # Scalar orientation from the exact finite unit-kernel image -/

public section

namespace ProCGroups.FiniteAlgebra

variable {G : Type*} [Group G]

/-- An exact image in the principal-unit kernel at Q² gives both parts of
scalar orientation, for the same supplied character. No primality of Q is used. -/
theorem scalarOrientation_of_range_eq_kernel (Q : ℕ) [NeZero Q]
    (θ : G →* (ZMod (Q ^ 2))ˣ)
    (hRange : θ.range =
      (ZMod.unitsMap (dvd_pow_self Q (by decide : (2 : ℕ) ≠ 0))).ker) :
    (∀ g, ∃ k : ZMod (Q ^ 2),
      (θ g : ZMod (Q ^ 2)) - 1 = k * (Q : ZMod (Q ^ 2))) ∧
    ∃ g, (θ g : ZMod (Q ^ 2)) = 1 - (Q : ZMod (Q ^ 2)) := by
  let hDiv := dvd_pow_self Q (by decide : (2 : ℕ) ≠ 0)
  let r := ZMod.castHom hDiv (ZMod Q)
  constructor
  · intro g
    let a : ZMod (Q ^ 2) := (θ g : ZMod (Q ^ 2)) - 1
    have hmem : θ g ∈ θ.range := ⟨g, rfl⟩
    rw [hRange] at hmem
    have hθ : ZMod.unitsMap hDiv (θ g) = 1 := MonoidHom.mem_ker.mp hmem
    have hred : r (θ g : ZMod (Q ^ 2)) = 1 :=
      congrArg (fun u : (ZMod Q)ˣ => (u : ZMod Q)) hθ
    have ha : (a.val : ZMod Q) = 0 := calc
      (a.val : ZMod Q) = r a := ZMod.natCast_val a
      _ = 0 := by
        change r ((θ g : ZMod (Q ^ 2)) - 1) = 0
        rw [map_sub, hred, map_one, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff a.val Q).mp ha
    refine ⟨(k : ZMod (Q ^ 2)), ?_⟩
    change a = (k : ZMod (Q ^ 2)) * (Q : ZMod (Q ^ 2))
    calc
      a = (a.val : ZMod (Q ^ 2)) := (ZMod.natCast_zmod_val a).symm
      _ = (k : ZMod (Q ^ 2)) * (Q : ZMod (Q ^ 2)) := by
        rw [hk, Nat.cast_mul, mul_comm]
  · have hsq : (Q : ZMod (Q ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (Q ^ 2)
    have hmul : (1 - (Q : ZMod (Q ^ 2))) * (1 + (Q : ZMod (Q ^ 2))) = 1 := calc
      (1 - (Q : ZMod (Q ^ 2))) * (1 + (Q : ZMod (Q ^ 2))) =
          1 - (Q : ZMod (Q ^ 2)) ^ 2 := by ring
      _ = 1 := by rw [hsq, sub_zero]
    let u : (ZMod (Q ^ 2))ˣ :=
      Units.mkOfMulEqOne (1 - (Q : ZMod (Q ^ 2))) (1 + (Q : ZMod (Q ^ 2))) hmul
    have hu : u ∈ (ZMod.unitsMap hDiv).ker := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      change r (1 - (Q : ZMod (Q ^ 2))) = 1
      rw [map_sub, map_one, map_natCast, ZMod.natCast_self, sub_zero]
    rw [← hRange] at hu
    obtain ⟨g, hg⟩ := hu
    exact ⟨g, congrArg (fun x : (ZMod (Q ^ 2))ˣ => (x : ZMod (Q ^ 2))) hg⟩

end ProCGroups.FiniteAlgebra
