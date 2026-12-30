/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Specializing roots of unity through an integral coefficient ring

If an integer is a unit in a domain, distinct roots of that order
remain distinct under every homomorphism to a nonzero ring. When
the domain contains all the roots, this gives a bijection on the
roots in each residue field. The integral closure inside the given
algebraically closed field supplies all these roots at once.
-/

public section

universe u v

namespace EtaleCohomology

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Restriction on roots of invertible order is injective even when
the underlying ring homomorphism is a specialization. -/
theorem restrictRootsOfUnity_injective_of_isUnit [IsDomain R]
    {B : Type v} [CommRing B] [Nontrivial B] (f : R →+* B)
    (hn : IsUnit (n : R)) : Function.Injective (restrictRootsOfUnity f n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro ζ hζ
  have hf : f ((ζ : Rˣ) : R) = 1 :=
    congrArg (fun z : rootsOfUnity n B => ((z : Bˣ) : B)) hζ
  apply rootsOfUnity.coe_injective
  change ((ζ : Rˣ) : R) = 1
  by_contra h
  obtain ⟨y, hy⟩ :=
    sub_one_dvd_natCast_of_pow_eq_one ((mem_rootsOfUnity' n _).mp ζ.property) h
  apply (hn.map f).ne_zero
  rw [hy, map_mul, map_sub, hf, map_one, sub_self, zero_mul]

/-- A full set of roots of invertible order in the domain specializes
bijectively to the roots of unity in every field over the domain. -/
theorem restrictRootsOfUnity_bijective_of_card [IsDomain R] [NeZero n]
    {F : Type v} [Field F] (f : R →+* F)
    (hn : IsUnit (n : R)) (hc : Nat.card (rootsOfUnity n R) = n) :
    Function.Bijective (restrictRootsOfUnity f n) := by
  apply (restrictRootsOfUnity_injective_of_isUnit f hn).bijective_of_nat_card_le
  rw [hc]
  exact card_rootsOfUnity F n

variable (R) (K : Type v) [Field K] [Algebra R K]

/-- Every root of unity in the field comes from its integral closure
over the coefficient ring. -/
theorem restrictRootsOfUnity_integralClosure_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (restrictRootsOfUnity (algebraMap (integralClosure R K) K) n) := by
  constructor
  · intro x y h
    apply rootsOfUnity.coe_injective
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n K => ((z : Kˣ) : K)) h
  · intro ζ
    have hζ := (mem_rootsOfUnity' n _).mp ζ.property
    have h : IsIntegral R ((ζ : Kˣ) : K) :=
      IsIntegral.of_pow (NeZero.pos n) (by rw [hζ]; exact isIntegral_one)
    let z : integralClosure R K := ⟨((ζ : Kˣ) : K), h⟩
    have hz : z ^ n = 1 := by
      apply Subtype.ext
      change ((ζ : Kˣ) : K) ^ n = 1
      exact hζ
    exact ⟨rootsOfUnity.mkOfPowEq z hz, rootsOfUnity.coe_injective rfl⟩

/-- In a separably closed field of characteristic prime to the order,
the integral closure already has the maximum number of roots. -/
theorem card_rootsOfUnity_integralClosure [IsSepClosed K] [NeZero n] (hn : IsUnit (n : K)) :
    Nat.card (rootsOfUnity n (integralClosure R K)) = n := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  exact (Nat.card_congr (Equiv.ofBijective _
    (restrictRootsOfUnity_integralClosure_bijective R K n))).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity K n)

end EtaleCohomology
