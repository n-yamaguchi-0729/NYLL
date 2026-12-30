/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRemainderLifting
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Lifting a prescribed residue basis to a cyclic-coefficient basis -/

public section

open Module

namespace ProCGroups.FiniteAlgebra

/-- A basis of the given reduction lifts to an actual basis over Z/(p^s)
when the original kernel and cardinality have the required sizes. The
resulting equivalence still reduces to the originally specified basis. -/
theorem exists_primePowerLinearEquiv_lifting_basis
    (p s d : ℕ) [NeZero p]
    (M V : Type*) [AddCommGroup M] [AddCommGroup V]
    [Module (ZMod (p ^ s)) M] [Module (ZMod p) V]
    (r : M →+ V) (hr : Function.Surjective r)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (b : Basis (Fin d) (ZMod p) V)
    (hCard : Nat.card M = (p ^ s) ^ d) :
    ∃ e : (Fin d → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)] M,
      ∀ i : Fin d, r (e (Pi.single i 1)) = b i := by
  classical
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (NeZero.ne p)⟩
  let R := ZMod (p ^ s)
  let v : Fin d → M := fun i => (hr (b i)).choose
  have hv (i : Fin d) : r (v i) = b i := (hr (b i)).choose_spec
  let f : (Fin d → R) →ₗ[R] M :=
    ∑ i : Fin d, (LinearMap.proj i).smulRight (v i)
  have hf_apply (x : Fin d → R) : f x = ∑ i : Fin d, x i • v i := by
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hReduction (y : V) :
      r (f (fun i => ((b.equivFun y i).val : R))) = y := by
    rw [hf_apply, map_sum]
    calc
      (∑ i : Fin d, r (((b.equivFun y i).val : R) • v i)) =
          ∑ i : Fin d, b.equivFun y i • b i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.cast_smul_eq_nsmul, map_nsmul, hv,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      _ = y := b.sum_equivFun y
  have hLift (y : M) : ∃ x : Fin d → R, ∃ z : M, y = f x + p • z := by
    let x : Fin d → R := fun i => ((b.equivFun (r y) i).val : R)
    have hz : r (y - f x) = 0 := by
      rw [map_sub]
      change r y - r (f (fun i => ((b.equivFun (r y) i).val : R))) = 0
      rw [hReduction, sub_self]
    obtain ⟨z, hz⟩ := hKer (y - f x) hz
    exact ⟨x, z, (sub_eq_iff_eq_add.mp hz.symm).trans (add_comm _ _)⟩
  have hSize : Nat.card (Fin d → R) = Nat.card M := by
    simpa only [R, Nat.card_fun, Nat.card_fin, Nat.card_zmod] using hCard.symm
  have hBij := primePowerLinearMap_bijective_of_remainders_card p s f hLift hSize
  refine ⟨LinearEquiv.ofBijective f hBij, fun i => ?_⟩
  change r (f (Pi.single i 1)) = b i
  rw [hf_apply]
  have hSingle : (∑ j : Fin d, ((Pi.single i (1 : R) : Fin d → R) j) • v j) = v i := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_smul]
    · exact fun h => (h (Finset.mem_univ i)).elim
  exact (congrArg r hSingle).trans (hv i)

end ProCGroups.FiniteAlgebra
