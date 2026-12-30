/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.EllPowerCoordinates
public import Mathlib.NumberTheory.Padics.RingHoms
import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit

/-!
# Changing the compatible system of primitive roots

Every compatible family of cyclic automorphisms is given by one
nonzero adic scalar. Consequently, changing the chosen roots when
passing to a geometric fibre only rescales the rational Kummer class.
-/

public section

universe u

open EtaleCohomology.Classical

namespace EtaleCohomology.EllPowerCoordinates

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem exists_scalar_of_compatible
    (g : ∀ r : ℕ, ellPowerCoefficients.{u} ℓ r ≃+ ellPowerCoefficients.{u} ℓ r)
    (hg : ∀ (r : ℕ) (x : ellPowerCoefficients.{u} ℓ (r + 1)),
      ellPowerReduction ℓ r (g (r + 1) x) = g r (ellPowerReduction ℓ r x)) :
    ∃ a : ℤ_[ℓ], a ≠ 0 ∧ ∀ (r : ℕ) (x : ellPowerCoefficients.{u} ℓ r),
      g r x = a.appr (r + 1) • x := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let t (r : ℕ) : ellPowerCoefficients.{u} ℓ r := ULift.up 1
  have ht (r : ℕ) : ellPowerReduction ℓ r (t (r + 1)) = t r :=
    congrArg ULift.up (map_one
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1))) (ZMod (ℓ ^ (r + 1)))))
  let z : ∀ r : ℕ, ZMod (ℓ ^ r)
    | 0 => 0
    | r + 1 => (g r (t r)).down
  have hz (r : ℕ) : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r))
      (ZMod (ℓ ^ r)) (z (r + 1)) = z r := by
    cases r with
    | zero =>
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ r =>
      exact congrArg ULift.down ((hg r (t (r + 1))).trans (congrArg (g r) (ht r)))
  obtain ⟨a, ha⟩ := PadicInt.exists_of_compatible_residues z hz
  refine ⟨a, ?_, fun r x => ?_⟩
  · intro h
    have h0 : (g 0 (t 0)).down = 0 :=
      (ha 1).symm.trans (by rw [h, map_zero])
    have hs : g 0 (t 0) = 0 := ULift.ext h0
    have h1 : t 0 = 0 := (g 0).injective (hs.trans (map_zero (g 0)).symm)
    have : Fact (1 < ℓ ^ (0 + 1)) :=
      ⟨by simpa only [Nat.zero_add, pow_one] using (Fact.out : ℓ.Prime).one_lt⟩
    exact one_ne_zero (show (1 : ZMod (ℓ ^ (0 + 1))) = 0 from congrArg ULift.down h1)
  · have hx : x.down.val • t r = x := by
      apply ULift.ext
      change x.down.val • (1 : ZMod (ℓ ^ (r + 1))) = x.down
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    calc
      g r x = x.down.val • g r (t r) := by rw [← map_nsmul, hx]
      _ = a.appr (r + 1) • x := by
        apply ULift.ext
        change x.down.val • (g r (t r)).down = a.appr (r + 1) • x.down
        have ha' : (a.appr (r + 1) : ZMod (ℓ ^ (r + 1))) = (g r (t r)).down := ha (r + 1)
        rw [nsmul_eq_mul, nsmul_eq_mul, ha', ZMod.natCast_zmod_val, mul_comm]

/-- Replacing all the compatible coordinates amounts to applying the
same nonzero adic scalar at every finite level. -/
theorem exists_scalar {R : Type u} [CommRing R] (c d : EllPowerCoordinates R ℓ) :
    ∃ a : ℤ_[ℓ], a ≠ 0 ∧ ∀ (r : ℕ) (x : ellPowerCoefficients.{u} ℓ r),
      c.equiv r x = d.equiv r (a.appr (r + 1) • x) := by
  let g (r : ℕ) := (c.equiv r).trans (d.equiv r).symm
  have he (r : ℕ) (x : ellPowerCoefficients.{u} ℓ r) :
      d.equiv r (g r x) = c.equiv r x := (d.equiv r).apply_symm_apply _
  have hg (r : ℕ) (x : ellPowerCoefficients.{u} ℓ (r + 1)) :
      ellPowerReduction ℓ r (g (r + 1) x) = g r (ellPowerReduction ℓ r x) := by
    apply (d.equiv r).injective
    rw [he]
    apply Additive.toMul.injective
    apply rootsOfUnity.coe_injective
    change (((d.equiv r _).toMul : Rˣ) : R) = (((c.equiv r _).toMul : Rˣ) : R)
    rw [← d.reduction, ← c.reduction, he]
  obtain ⟨a, ha, h⟩ := exists_scalar_of_compatible g hg
  exact ⟨a, ha, fun r x => (he r x).symm.trans (congrArg (d.equiv r) (h r x))⟩

end EtaleCohomology.EllPowerCoordinates
