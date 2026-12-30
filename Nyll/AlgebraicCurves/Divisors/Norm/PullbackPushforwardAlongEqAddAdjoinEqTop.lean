/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegExchangeAdd

import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite
import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

/-!
# Base change with two components

The matrix entries of a correspondence count places over a pair of
points with the product of the two local weights. The exchange identity
adds these entries before they are applied to the divisor.
-/

public section

namespace AlgebraicCurve.Divisor

theorem pushforward_pullback_apply_pairs
    {K F A B Z : Type*} [Field K] [Field F] [Field A] [Field B] [Field Z]
    [Algebra K F] [Algebra K A] [Algebra K B] [Algebra K Z]
    [Algebra F A] [Algebra F B] [Algebra A Z] [Algebra B Z] [Algebra F Z]
    [IsScalarTower K F A] [IsScalarTower K F B] [IsScalarTower K A Z] [IsScalarTower K B Z]
    [IsScalarTower K F Z] [IsScalarTower F A Z] [IsScalarTower F B Z]
    [Algebra.IsIntegral F A] [Algebra.IsIntegral F B] [Algebra.IsIntegral A Z]
    [Algebra.IsIntegral B Z] [Algebra.IsIntegral F Z] [HasPrincipalDivisors K Z]
    [DecidableEq (Place K F)] [DecidableEq (Place K A)] (D : Divisor K A) (v : Place K B) :
    pushforward B (pullback Z D) v =
      ∑ w ∈ D.support with w.restrict F = v.restrict F,
        D w * ((∑ W ∈ v.fiber Z with W.restrict A = w,
          W.ramificationIndex A * W.inertiaDeg B : ℕ) : ℤ) := by
  let T := D.support.filter fun w => w.restrict F = v.restrict F
  rw [pushforward_apply_fiber]
  trans ∑ w ∈ T, ∑ W ∈ v.fiber Z,
    if W.restrict A = w then D w * ((W.ramificationIndex A * W.inertiaDeg B : ℕ) : ℤ) else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W hW => ?_
    have same : (W.restrict A).restrict F = v.restrict F := by
      rw [← Place.mem_fiber.mp hW, Place.restrict_restrict_eq_restrict,
        Place.restrict_restrict_eq_restrict]
    rw [pullback_apply, Finset.sum_ite_eq]
    by_cases inside : W.restrict A ∈ D.support
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨inside, same⟩), Nat.cast_mul,
        mul_comm (W.ramificationIndex A : ℤ) (D (W.restrict A)), mul_assoc]
    · rw [ite_eq_right (fun h => inside (Finset.mem_filter.mp h).1),
        Finsupp.notMem_support_iff.mp inside, mul_zero, zero_mul]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, Nat.cast_sum, Finset.mul_sum]

end AlgebraicCurve.Divisor

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_pullbackAlong_pushforwardAlong_eq_add_of_adjoin_eq_top

open AlgebraicCurve

namespace X2Glue

theorem algebra_adjoin_eq_top_of_intermediateField {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E] [FiniteDimensional F E]
    {S : Set E} (hS : IntermediateField.adjoin K S = ⊤) : Algebra.adjoin F S = ⊤ := by
  have le : IntermediateField.adjoin K S ≤ (IntermediateField.adjoin F S).restrictScalars K :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin F S)
  rw [hS] at le
  have full : IntermediateField.adjoin F S = ⊤ := top_unique fun _ hx => le hx
  have alg : ∀ x ∈ S, IsAlgebraic F x := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg).symm.trans
    (by rw [full, IntermediateField.top_toSubalgebra])

end X2Glue

theorem _root_.AlgebraicCurve.Divisor.pullbackAlong_pushforwardAlong_eq_add_of_adjoin_eq_top
    {K F F₁ F₂ Z Z' : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
    [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z] [Algebra K Z'] [CharZero K]
    [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K Z] [HasPrincipalDivisors K Z']
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
    (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z) (s : F₁ →ₐ[K] Z') (s' : F₂ →ₐ[K] Z')
    (hsq : u.comp φ = u'.comp ψ') (hsq' : s.comp φ = s'.comp ψ')
    (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
    (hu : u.toRingHom.IsIntegral) (hu' : u'.toRingHom.IsIntegral)
    (hs : s.toRingHom.IsIntegral) (hs' : s'.toRingHom.IsIntegral)
    (hφfin : FiniteAlong K φ) (hψ'fin : FiniteAlong K ψ')
    (hufin : FiniteAlong K u) (hu'fin : FiniteAlong K u')
    (hsfin : FiniteAlong K s) (hs'fin : FiniteAlong K s')
    (hgen : IntermediateField.adjoin K (Set.range u ∪ Set.range u') = ⊤)
    (hgen' : IntermediateField.adjoin K (Set.range s ∪ Set.range s') = ⊤)
    (hdeg : finrankAlong K u' + finrankAlong K s' = finrankAlong K φ)
    (hne : ∃ (a : F₁) (b : F₂), s a = s' b ∧ u a ≠ u' b)
    (D : Divisor K F₂) :
    Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D)
      = Divisor.pushforwardAlong u hu (Divisor.pullbackAlong u' hu' D)
        + Divisor.pushforwardAlong s hs (Divisor.pullbackAlong s' hs' D) := by
  classical
  let : Algebra F F₂ := algebraAlong ψ'
  let : Algebra F F₁ := algebraAlong φ
  have : Algebra.IsIntegral F F₂ := isIntegral_along ψ' hψ'
  have : Algebra.IsIntegral F F₁ := isIntegral_along φ hφ
  have : IsScalarTower K F F₂ := isScalarTower_along ψ'
  have : IsScalarTower K F F₁ := isScalarTower_along φ
  have : FiniteDimensional F F₂ := hψ'fin
  have : FiniteDimensional F F₁ := hφfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra F Z := algebraAlong (u.comp φ)
  let : Algebra F₁ Z := algebraAlong u
  let : Algebra F₂ Z := algebraAlong u'
  have : IsScalarTower K F Z := isScalarTower_along (u.comp φ)
  have : IsScalarTower K F₁ Z := isScalarTower_along u
  have : IsScalarTower K F₂ Z := isScalarTower_along u'
  have : IsScalarTower F F₁ Z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F₂ Z := IsScalarTower.of_algebraMap_eq (AlgHom.congr_fun hsq)
  have : Algebra.IsIntegral F₁ Z := isIntegral_along u hu
  have : Algebra.IsIntegral F₂ Z := isIntegral_along u' hu'
  have : FiniteDimensional F₁ Z := hufin
  have : FiniteDimensional F₂ Z := hu'fin
  have : FiniteDimensional F Z := Module.Finite.trans F₁ Z
  have : Algebra.IsIntegral F Z := Algebra.IsIntegral.of_finite F Z
  have fullZ : Algebra.adjoin F (Set.range u' ∪ Set.range u) = ⊤ := by
    rw [Set.union_comm]
    exact X2Glue.algebra_adjoin_eq_top_of_intermediateField (K := K) hgen
  let : Algebra F Z' := algebraAlong (s.comp φ)
  let : Algebra F₁ Z' := algebraAlong s
  let : Algebra F₂ Z' := algebraAlong s'
  have : IsScalarTower K F Z' := isScalarTower_along (s.comp φ)
  have : IsScalarTower K F₁ Z' := isScalarTower_along s
  have : IsScalarTower K F₂ Z' := isScalarTower_along s'
  have : IsScalarTower F F₁ Z' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F₂ Z' := IsScalarTower.of_algebraMap_eq (AlgHom.congr_fun hsq')
  have : Algebra.IsIntegral F₁ Z' := isIntegral_along s hs
  have : Algebra.IsIntegral F₂ Z' := isIntegral_along s' hs'
  have : FiniteDimensional F₁ Z' := hsfin
  have : FiniteDimensional F₂ Z' := hs'fin
  have : FiniteDimensional F Z' := Module.Finite.trans F₁ Z'
  have : Algebra.IsIntegral F Z' := Algebra.IsIntegral.of_finite F Z'
  have fullZ' : Algebra.adjoin F (Set.range s' ∪ Set.range s) = ⊤ := by
    rw [Set.union_comm]
    exact X2Glue.algebra_adjoin_eq_top_of_intermediateField (K := K) hgen'
  change Divisor.pullback F₁ (Divisor.pushforward F D) =
    Divisor.pushforward F₁ (Divisor.pullback Z D) +
      Divisor.pushforward F₁ (Divisor.pullback Z' D)
  ext v
  rw [add_apply, Divisor.pullback_apply, Divisor.pushforward_apply,
    ← Finset.sum_filter, Finset.mul_sum,
    Divisor.pushforward_pullback_apply_pairs (F := F) (Z := Z),
    Divisor.pushforward_pullback_apply_pairs (F := F) (Z := Z'), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mul_comm, mul_assoc, ← mul_add, ← Nat.cast_add, ← Nat.cast_mul]
  apply congrArg (fun m : ℕ => D w * (m : ℤ))
  symm
  refine Place.sum_ramificationIndex_mul_inertiaDeg_exchange_add
    (K := K) (F := F) (F₁ := F₂) (F₂ := F₁) (Z := Z) (Z' := Z')
    fullZ fullZ' hdeg hne w v (Finset.mem_filter.mp hw).2 _ ?_ _ ?_
  · intro W
    rw [Finset.mem_filter, Place.mem_fiber, and_comm]
  · intro W
    rw [Finset.mem_filter, Place.mem_fiber, and_comm]

end Divisor_pullbackAlong_pushforwardAlong_eq_add_of_adjoin_eq_top
end AlgebraicCurves.Divisors.Proofs
