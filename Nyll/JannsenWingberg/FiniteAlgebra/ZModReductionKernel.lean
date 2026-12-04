/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.GroupWithZero.Divisibility

/-! # The original coefficient reduction and scalar kernels -/

public section

namespace ProCGroups.FiniteAlgebra

/-- In Z/(m*k), annihilation by k is exactly divisibility of the original
least nonnegative representative by m. -/
theorem zmod_nsmul_zero_iff_dvd_val (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (x : ZMod (m * k)) : k • x = 0 ↔ m ∣ x.val := by
  let : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  constructor
  · intro hx
    have hCast : ((k * x.val : ℕ) : ZMod (m * k)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact (nsmul_eq_mul k x).symm.trans hx
    have hDiv := (ZMod.natCast_eq_zero_iff (k * x.val) (m * k)).mp hCast
    have hDiv' : k * m ∣ k * x.val :=
      (dvd_of_eq (Nat.mul_comm k m)).trans hDiv
    exact (Nat.mul_dvd_mul_iff_left hk).mp hDiv'
  · intro hx
    have hDiv : m * k ∣ k * x.val :=
      (dvd_of_eq (Nat.mul_comm m k)).trans (Nat.mul_dvd_mul_left k hx)
    have hCast := (ZMod.natCast_eq_zero_iff (k * x.val) (m * k)).mpr hDiv
    rw [Nat.cast_mul, ZMod.natCast_zmod_val] at hCast
    exact (nsmul_eq_mul k x).trans hCast

/-- The actual coefficient reduction modulo m has the same kernel as
multiplication by k on Z/(m*k). -/
theorem zmod_reduction_eq_zero_iff_nsmul_zero (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (x : ZMod (m * k)) :
    ZMod.castHom (dvd_mul_right m k) (ZMod m) x = 0 ↔ k • x = 0 := by
  let : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  let r := ZMod.castHom (dvd_mul_right m k) (ZMod m)
  have hCast : r x = (x.val : ZMod m) :=
    (congrArg r (ZMod.natCast_zmod_val x).symm).trans (map_natCast r x.val)
  change r x = 0 ↔ k • x = 0
  rw [hCast, ZMod.natCast_eq_zero_iff]
  exact (zmod_nsmul_zero_iff_dvd_val m k hm hk x).symm

/-- The scalar kernel inside the original cyclic coefficient consists
exactly of the m-fold multiples in that same coefficient. -/
theorem zmod_nsmul_zero_iff_exists_nsmul (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (x : ZMod (m * k)) : k • x = 0 ↔ ∃ y : ZMod (m * k), m • y = x := by
  let : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (zmod_nsmul_zero_iff_dvd_val m k hm hk x).mp hx
    refine ⟨(a : ZMod (m * k)), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]
  · rintro ⟨y, hy⟩
    rw [← hy, ← mul_nsmul]
    exact ZModModule.char_nsmul_eq_zero (n := m * k) y

/-- An actual free coordinate equivalence carries the same scalar-kernel
identity to its original module; no alternate module structure is chosen. -/
theorem exists_nsmul_eq_of_mul_nsmul_eq_zero
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    {ι M : Type*} [AddCommGroup M] [Module (ZMod (m * k)) M]
    (e : (ι → ZMod (m * k)) ≃ₗ[ZMod (m * k)] M) (x : M) (hx : k • x = 0) :
    ∃ y : M, m • y = x := by
  classical
  have hCoords : k • e.symm x = 0 := by
    have h := congrArg e.symm hx
    rw [map_nsmul, map_zero] at h
    exact h
  have hEach (i : ι) : ∃ y : ZMod (m * k), m • y = e.symm x i :=
    (zmod_nsmul_zero_iff_exists_nsmul m k hm hk (e.symm x i)).mp (congrFun hCoords i)
  let y : ι → ZMod (m * k) := fun i => (hEach i).choose
  have hy (i : ι) : m • y i = e.symm x i := (hEach i).choose_spec
  refine ⟨e y, ?_⟩
  apply e.symm.injective
  rw [map_nsmul, e.symm_apply_apply]
  exact funext hy

end ProCGroups.FiniteAlgebra
