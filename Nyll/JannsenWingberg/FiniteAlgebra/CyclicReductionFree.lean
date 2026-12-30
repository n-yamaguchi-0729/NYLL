/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ZModReductionKernel
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Surjectivity from the original scalar kernel and finite free coordinates -/

public section

namespace ProCGroups.FiniteAlgebra

/-- A map with the original scalar kernel is surjective when its target has
the cardinality of the reduction of the given free coordinates. -/
theorem surjective_of_cyclic_free_kernel
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    {ι M V : Type*} [Finite ι] [AddCommGroup M] [Module (ZMod (m * k)) M]
    [AddCommGroup V] [Finite V]
    (e : (ι → ZMod (m * k)) ≃ₗ[ZMod (m * k)] M) (r : M →+ V)
    (hKernel : ∀ x : M, r x = 0 ↔ k • x = 0)
    (hCard : Nat.card V = m ^ Nat.card ι) : Function.Surjective r := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  let lift : (ι → ZMod m) → (ι → ZMod (m * k)) :=
    fun v i => ((v i).val : ZMod (m * k))
  let g : (ι → ZMod m) → V := fun v => r (e (lift v))
  have hInjective : Function.Injective g := by
    intro v w h
    have hZero : r (e (lift v - lift w)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact h
    have hAnn : k • e (lift v - lift w) = 0 :=
      (hKernel (e (lift v - lift w))).mp hZero
    have hCoords : k • (lift v - lift w) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      exact hAnn
    funext i
    have hi : k • (lift v i - lift w i) = 0 := congrFun hCoords i
    have hi' := (zmod_reduction_eq_zero_iff_nsmul_zero m k hm hk
      (lift v i - lift w i)).mpr hi
    change ZMod.castHom (dvd_mul_right m k) (ZMod m)
      (((v i).val : ZMod (m * k)) - ((w i).val : ZMod (m * k))) = 0 at hi'
    rw [map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_eq_zero] at hi'
    exact hi'
  have hCard' : Nat.card (ι → ZMod m) = Nat.card V := by
    rw [Nat.card_fun, Nat.card_zmod, hCard]
  have hg : Function.Surjective g :=
    ((Nat.bijective_iff_injective_and_card g).mpr ⟨hInjective, hCard'⟩).2
  intro v
  obtain ⟨w, hw⟩ := hg v
  exact ⟨e (lift w), hw⟩

end ProCGroups.FiniteAlgebra
