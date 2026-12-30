/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.IntegralRoots
public import Nyll.EtaleFundamentalGroups.Cohomology.KummerPowerCoefficients

/-!
# Compatible coordinates at all positive powers of a prime

The actual system of roots used over an algebraically closed field
lives in the integral closure of any coefficient ring in that field.
It specializes along arbitrary coefficient homomorphisms to fields
provided the prime is a unit in the coefficient ring.
-/

@[expose] public noncomputable section

universe u

open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology

/-- A choice of cyclic coordinates at all levels, compatible with taking
the prime-th power and reduction of the cyclic coefficient group. -/
structure EllPowerCoordinates (R : Type u) [CommRing R] (ℓ : ℕ) where
  /-- The chosen cyclic coordinates. -/
  equiv (r : ℕ) : ellPowerCoefficients.{u} ℓ r ≃+ Additive (rootsOfUnity (ℓ ^ (r + 1)) R)
  /-- The transition on units is the prime-th power. -/
  reduction (r : ℕ) (x : ellPowerCoefficients.{u} ℓ (r + 1)) :
    (((equiv (r + 1) x).toMul : Rˣ) : R) ^ ℓ =
      (((equiv r (ellPowerReduction ℓ r x)).toMul : Rˣ) : R)

namespace EllPowerCoordinates

variable {ℓ : ℕ} [Fact ℓ.Prime] {R K : Type u} [CommRing R] [Field K]

/-- The original compatible system used in the field-valued Kummer map. -/
def ofField [IsAlgClosed K] (hℓ : IsUnit (ℓ : K)) : EllPowerCoordinates K ℓ where
  equiv := ellPowerRootsCoefficientEquiv K ℓ hℓ
  reduction r x := by
    have h := congrArg (fun z : Additive (rootsOfUnity (ℓ ^ (r + 1)) K) =>
        ((z.toMul : Kˣ) : K))
      (ellPowerRootsCoefficientEquiv_reduction K ℓ hℓ r x)
    have hdiv : ℓ ^ (r + 1 + 1) / ℓ ^ (r + 1) = ℓ := by
      rw [pow_succ ℓ (r + 1), Nat.mul_div_cancel_left ℓ
        (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))]
    change ((((ellPowerRootsCoefficientEquiv K ℓ hℓ (r + 1) x).toMul : Kˣ) ^
      (ℓ ^ (r + 1 + 1) / ℓ ^ (r + 1)) : Kˣ) : K) = _ at h
    rw [Units.val_pow_eq_pow_val, hdiv] at h
    exact h

/-- The integral closure is enough to define every level of a compatible
system given in the field. -/
def overIntegralClosure (R : Type u) [CommRing R] [Algebra R K]
    (d : EllPowerCoordinates K ℓ) : EllPowerCoordinates (integralClosure R K) ℓ := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let S := integralClosure R K
  let ι := algebraMap S K
  let e (r : ℕ) := (MulEquiv.ofBijective (restrictRootsOfUnity ι (ℓ ^ (r + 1)))
    (restrictRootsOfUnity_integralClosure_bijective R K (ℓ ^ (r + 1)))).toAdditive
  let χ (r : ℕ) := (d.equiv r).trans (e r).symm
  have hχ (r : ℕ) (x : ellPowerCoefficients.{u} ℓ r) :
      ι (((χ r x).toMul : Sˣ) : S) = (((d.equiv r x).toMul : Kˣ) : K) :=
    congrArg (fun z : Additive (rootsOfUnity (ℓ ^ (r + 1)) K) => ((z.toMul : Kˣ) : K))
      ((e r).apply_symm_apply (d.equiv r x))
  refine ⟨χ, fun r x => ?_⟩
  apply (show Function.Injective ι from Subtype.val_injective)
  rw [map_pow, hχ, hχ, d.reduction]

/-- The coordinates themselves certify the number of roots at every level. -/
theorem card (d : EllPowerCoordinates R ℓ) (r : ℕ) :
    Nat.card (rootsOfUnity (ℓ ^ (r + 1)) R) = ℓ ^ (r + 1) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let e : rootsOfUnity (ℓ ^ (r + 1)) R ≃ ZMod (ℓ ^ (r + 1)) :=
    (d.equiv r).toEquiv.symm.trans Equiv.ulift
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- Specialize an entire system to a field in one operation. -/
def specialize [IsDomain R] (c : EllPowerCoordinates R ℓ) (φ : R →+* K)
    (hℓ : IsUnit (ℓ : R)) : EllPowerCoordinates K ℓ where
  equiv r := by
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    exact (c.equiv r).trans (MulEquiv.ofBijective (restrictRootsOfUnity φ (ℓ ^ (r + 1)))
      (restrictRootsOfUnity_bijective_of_card φ
        (by simpa only [Nat.cast_pow] using hℓ.pow (r + 1)) (c.card r))).toAdditive
  reduction r x := by
    exact (map_pow φ (((c.equiv (r + 1) x).toMul : Rˣ) : R) ℓ).symm.trans
      (congrArg φ (c.reduction r x))

end EllPowerCoordinates

end EtaleCohomology
