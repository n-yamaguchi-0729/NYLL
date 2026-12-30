/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluation
public import Nyll.JannsenWingberg.Tame.TameCharacters

/-! # Tame conjugation preserves the evaluation of original Kummer classes -/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ContinuousCohomology
open ProCGroups ProCGroups.ProC

namespace JannsenWingberg.Arithmetic

/-- A continuous map from an open tame subgroup to a discrete group of `p`-power
exponent is trivial on the intersection with tame inertia. -/
theorem tameCharacter_eq_one_of_mem_inertia (p : ℕ) (J : OpenSubgroup (TamePresentation.Carrier p))
    {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : J →ₜ* A) (r : ℕ) (hA : ∀ a : A, a ^ p ^ r = 1)
    (x : J) (hx : (x : TamePresentation.Carrier p) ∈ TamePresentation.inertiaSubgroup p) :
    χ x = 1 := by
  let T := TamePresentation.Carrier p
  let U : Set T := Subtype.val '' (χ ⁻¹' {1})
  have hU : IsOpen U := (J.isOpen.isOpenEmbedding_subtypeVal.isOpenMap) _
    ((isOpen_discrete _).preimage χ.continuous_toFun)
  have hUone : (1 : T) ∈ U := ⟨1, Set.mem_singleton_iff.mpr (map_one χ), rfl⟩
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hU hUone
  let π := OpenNormalSubgroup.quotientProj N
  let inertia := Subgroup.zpowers (π (TamePresentation.tau p))
  have hInertia : TamePresentation.inertiaSubgroup p ≤ inertia.comap π.toMonoidHom := by
    unfold TamePresentation.inertiaSubgroup
    apply Subgroup.topologicalClosure_minimal
    · exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers (π (TamePresentation.tau p)))
    · exact (isClosed_discrete (inertia : Set _)).preimage π.continuous_toFun
  let n := orderOf (π (TamePresentation.tau p))
  have hDeg : π ((x : T) ^ n) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (hInertia hx))
  obtain ⟨y, hy, hxy⟩ := hN (OpenNormalSubgroup.quotientProj_eq_one_iff.mp hDeg)
  have hχ : χ (x ^ n) = 1 := (Subtype.ext hxy : y = x ^ n) ▸ hy
  have hn : orderOf (χ x) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr ((map_pow χ x n).symm.trans hχ)
  have hp : orderOf (χ x) ∣ p ^ r := orderOf_dvd_iff_pow_eq_one.mpr (hA (χ x))
  have hc : n.Coprime (p ^ r) :=
    (orderOf_map_coprime_of_tame_relation π.toMonoidHom
      (TamePresentation.relation p)).pow_right r
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hn hp))

/-- Tame conjugation preserves the restriction of a `p`-power character to a
normal open tame subgroup. The target can be any discrete group of that exponent. -/
theorem tameCharacter_conjNormal_eq (p : ℕ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : (J : Subgroup (TamePresentation.Carrier p)) →ₜ* A)
    (r : ℕ) (hA : ∀ a : A, a ^ p ^ r = 1) (t : TamePresentation.Carrier p)
    (x : (J : Subgroup (TamePresentation.Carrier p))) : χ (MulAut.conjNormal t x) = χ x := by
  let y := MulAut.conjNormal t x * x⁻¹
  have hy : (y : TamePresentation.Carrier p) ∈ TamePresentation.inertiaSubgroup p := by
    rw [← TamePresentation.degree_kernel_eq_inertiaSubgroup]
    change TamePresentation.degree p (t * x.val * t⁻¹ * x.val⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_right_comm ((TamePresentation.degree p) t) _ _, mul_inv_cancel, one_mul,
      mul_inv_cancel]
  have hh := tameCharacter_eq_one_of_mem_inertia p J.toOpenSubgroup χ r hA y hy
  change χ (MulAut.conjNormal t x * x⁻¹) = 1 at hh
  rw [map_mul, map_inv, mul_inv_eq_one] at hh
  exact hh

universe u

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Mu[" n "]" => separableMuTopRep K n

/-- On a tame section acting trivially on the `p^r`-th roots, the original Kummer
evaluation is unchanged by tame conjugation. -/
theorem kummerEvaluationFunctional_tameSection_conj (p r : ℕ) [NeZero (p ^ r)] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (p ^ r)) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    (s : (J : Subgroup (TamePresentation.Carrier p)) →ₜ* Absolute)
    (hAct : ∀ x : (J : Subgroup (TamePresentation.Carrier p)),
      ∀ m : Mu[p ^ r], (Mu[p ^ r]).ρ (s x) m = m)
    (t : TamePresentation.Carrier p) (a : (J : Subgroup (TamePresentation.Carrier p)))
    (y : continuousCohomology 1 Mu[p ^ r]) :
    kummerEvaluationFunctional K (p ^ r) hζ (s (MulAut.conjNormal t a))
      (hAct (MulAut.conjNormal t a)) y =
      kummerEvaluationFunctional K (p ^ r) hζ (s a) (hAct a) y := by
  obtain ⟨z, rfl⟩ := π_surjective (Mu[p ^ r]) 1 y
  let c := crossedHomOfCocycle (Mu[p ^ r]) z
  let e := separableMuCoordinates K (p ^ r) hζ
  let χ : (J : Subgroup (TamePresentation.Carrier p)) →ₜ* Multiplicative (ZMod (p ^ r)) :=
    { toFun := fun x => Multiplicative.ofAdd (e.symm (c.toFun (s x)))
      map_one' := by
        apply Multiplicative.toAdd.injective
        change e.symm (c.toFun (s 1)) = 0
        rw [map_one, c.map_one, map_zero]
      map_mul' := fun x w => by
        apply Multiplicative.toAdd.injective
        change e.symm (c.toFun (s (x * w))) =
          e.symm (c.toFun (s x)) + e.symm (c.toFun (s w))
        rw [map_mul, c.map_mul, hAct, map_add]
      continuous_toFun := by
        let : DiscreteTopology (Mu[p ^ r]) := separableMuTopRep_discrete K (p ^ r)
        exact (continuous_of_discreteTopology : Continuous (fun m : Mu[p ^ r] =>
          Multiplicative.ofAdd (e.symm m))).comp (c.continuous_toFun.comp s.continuous_toFun) }
  have hχ (a : Multiplicative (ZMod (p ^ r))) : a ^ p ^ r = 1 := by
    apply Multiplicative.toAdd.injective
    exact ZModModule.char_nsmul_eq_zero (n := p ^ r) a.toAdd
  have he := tameCharacter_conjNormal_eq p J χ r hχ t a
  rw [kummerEvaluationFunctional_apply, kummerEvaluationFunctional_apply,
    cohomologyOneEvaluation_π, cohomologyOneEvaluation_π]
  exact congrArg Multiplicative.toAdd he

end JannsenWingberg.Arithmetic
