/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.FieldTheory.Separable
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegExchange

import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite

/-!
# Base change for divisors

Group the places above a fixed place of B by restriction to A. The sum of
the local weights in each group gives the coefficient after base change.
-/

public section

open AlgebraicCurve

theorem
  _root_.AlgebraicCurve.Divisor.pullbackAlong_pushforwardAlong_eq_pushforwardAlong_pullbackAlong
    {K F A B E : Type*} [Field K] [Field F] [Field A] [Field B] [Field E]
    [Algebra K F] [Algebra K A] [Algebra K B] [Algebra K E]
    [HasPrincipalDivisors K B] [HasPrincipalDivisors K E]
    (a : F →ₐ[K] A) (b : F →ₐ[K] B) (a' : A →ₐ[K] E) (b' : B →ₐ[K] E)
    (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
    (ha' : a'.toRingHom.IsIntegral) (hb' : b'.toRingHom.IsIntegral)
    (hsq : b'.comp b = a'.comp a)
    (hfin : FiniteAlong K (a'.comp a)) (hsep : SeparableAlong K (a'.comp a))
    (hgen : Algebra.adjoin K (Set.range a' ∪ Set.range b') = ⊤)
    (hLD : finrankAlong K (a'.comp a) = finrankAlong K a * finrankAlong K b)
    (D : Divisor K A) :
    Divisor.pullbackAlong b hb (Divisor.pushforwardAlong a ha D) =
      Divisor.pushforwardAlong b' hb' (Divisor.pullbackAlong a' ha' D) := by
  classical
  let : Algebra F E := algebraAlong (a'.comp a)
  let : Algebra A E := algebraAlong a'
  let : Algebra B E := algebraAlong b'
  let : Algebra F A := algebraAlong a
  let : Algebra F B := algebraAlong b
  have : IsScalarTower K F E := isScalarTower_along (a'.comp a)
  have : IsScalarTower K A E := isScalarTower_along a'
  have : IsScalarTower K B E := isScalarTower_along b'
  have : IsScalarTower K F A := isScalarTower_along a
  have : IsScalarTower K F B := isScalarTower_along b
  have : IsScalarTower F B E := IsScalarTower.of_algebraMap_eq
    (fun t => (AlgHom.congr_fun hsq t).symm)
  have : IsScalarTower F A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A E := isIntegral_along a' ha'
  have : Algebra.IsIntegral B E := isIntegral_along b' hb'
  have : Algebra.IsIntegral F A := isIntegral_along a ha
  have : Algebra.IsIntegral F B := isIntegral_along b hb
  have : FiniteDimensional F E := hfin
  have : Algebra.IsSeparable F E := hsep
  have : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  have : FiniteDimensional F B := Module.Finite.left F B E
  have : FiniteDimensional F A := Module.Finite.left F A E
  have : FiniteDimensional A E := Module.Finite.of_restrictScalars_finite F A E
  have : FiniteDimensional B E := Module.Finite.of_restrictScalars_finite F B E
  let C := Algebra.adjoin F (Set.range a' ∪ Set.range b')
  have full : C = ⊤ := by
    have le : Algebra.adjoin K (Set.range a' ∪ Set.range b') ≤ C.restrictScalars K :=
      Algebra.adjoin_le fun _ hx => (Subalgebra.mem_restrictScalars K).mpr
        (Algebra.subset_adjoin hx)
    rw [hgen] at le
    exact top_unique fun _ hx => le hx
  change Divisor.pullback B (Divisor.pushforward F D) =
    Divisor.pushforward B (Divisor.pullback E D)
  ext v
  rw [Divisor.pullback_apply, Divisor.pushforward_apply, ← Finset.sum_filter,
    Finset.mul_sum, Divisor.pushforward_apply_fiber]
  let S := (v.fiber E).filter fun W => W.restrict A ∈ D.support
  let T := D.support.filter fun w => w.restrict F = v.restrict F
  have maps : ∀ W ∈ S, W.restrict A ∈ T := by
    intro W hW
    obtain ⟨hv, hd⟩ := Finset.mem_filter.mp hW
    refine Finset.mem_filter.mpr ⟨hd, ?_⟩
    rw [← Place.mem_fiber.mp hv, Place.restrict_restrict_eq_restrict,
      Place.restrict_restrict_eq_restrict]
  trans ∑ W ∈ S, Divisor.pullback E D W * (W.inertiaDeg B : ℤ)
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun W : Place K E => W.restrict A) maps]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hw
    let U := S.filter fun W => W.restrict A = w
    have pair : ∀ W, W ∈ U ↔ W.restrict A = w ∧ W.restrict B = v := by
      intro W
      simp only [U, S, Finset.mem_filter, Place.mem_fiber]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.symm ▸ hd⟩, h.1⟩⟩
    have localSum : ∑ W ∈ U, (W.ramificationIndex A : ℤ) * W.inertiaDeg B =
        (w.inertiaDeg F : ℤ) * v.ramificationIndex F := by
      exact_mod_cast Place.sum_ramificationIndex_mul_inertiaDeg_exchange
        (F := F) (F₁ := A) (F₂ := B) (E := E) full hLD (v.restrict F) w v hv rfl U pair
    rw [mul_comm, mul_assoc, ← localSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [Divisor.pullback_apply, ((pair W).mp hW).1, mul_comm (W.ramificationIndex A : ℤ) (D w),
      mul_assoc]
  · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro W hW h
    have off : W.restrict A ∉ D.support := fun hd => h (Finset.mem_filter.mpr ⟨hW, hd⟩)
    rw [Divisor.pullback_apply, Finsupp.notMem_support_iff.mp off, mul_zero, zero_mul]
