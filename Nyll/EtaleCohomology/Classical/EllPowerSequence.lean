/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short exact coefficient sequence for successive powers of ℓ

The inclusion is multiplication by the modulus at the quotient level.
Both it and the quotient map are compared with the coefficient reductions
used in the integral inverse limit.
-/

@[expose] public section

universe u

open CategoryTheory

namespace EtaleCohomology.Classical

private def cyclicInclusion (n m : ℕ) : ZMod m →+ ZMod (n * m) :=
  ZMod.lift m ⟨(Int.castAddHom (ZMod (n * m))).comp (AddMonoidHom.mulLeft (n : ℤ)), by
    change (((n : ℤ) * (m : ℤ) : ℤ) : ZMod (n * m)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]⟩

private theorem cyclicInclusion_intCast (n m : ℕ) (z : ℤ) :
    cyclicInclusion n m z = (((n : ℤ) * z : ℤ) : ZMod (n * m)) :=
  ZMod.lift_coe _ _ _

private theorem cyclicInclusion_injective {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Function.Injective (cyclicInclusion n m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [cyclicInclusion_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)).mp

private theorem cyclicInclusion_exact (n m : ℕ) :
    Function.Exact (cyclicInclusion n m) (ZMod.castHom (dvd_mul_right n m) (ZMod n)) := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, cyclicInclusion_intCast n m k⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [cyclicInclusion_intCast] at ha
    have he := congrArg (ZMod.castHom (dvd_mul_right n m) (ZMod n)) ha
    rw [map_intCast, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_mul_right (n : ℤ) k)] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp he.symm

/-- The reduction morphism on cyclic coefficients in the scheme universe. -/
def cyclicReduction {n N : ℕ} (h : n ∣ N) :
    AddCommGrpCat.of (ULift.{u} (ZMod N)) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod n)) :=
  AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (ZMod.castHom h (ZMod n) a.down)
      map_zero' := congrArg ULift.up (map_zero _)
      map_add' := fun _ _ => congrArg ULift.up (map_add _ _ _) }

private theorem cyclicReduction_shortExact {n m N : ℕ} (hn : 0 < n)
    (h : n ∣ N) (k : m ∣ N) (e : N = n * m) :
    ∃ j : AddCommGrpCat.of (ULift.{u} (ZMod m)) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod N)),
      ∃ w : j ≫ cyclicReduction h = 0,
        (ShortComplex.mk j _ w).ShortExact ∧ j ≫ cyclicReduction k = n • 𝟙 _ := by
  subst N
  let j : ULift.{u} (ZMod m) →+ ULift.{u} (ZMod (n * m)) :=
    { toFun := fun x => ULift.up (cyclicInclusion n m x.down)
      map_zero' := congrArg ULift.up (map_zero _)
      map_add' := fun _ _ => congrArg ULift.up (map_add _ _ _) }
  have w : ∀ x, ZMod.castHom h (ZMod n) (j x).down = 0 :=
    fun x => (cyclicInclusion_exact n m _).mpr ⟨x.down, rfl⟩
  refine ⟨AddCommGrpCat.ofHom j, AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    congrArg ULift.up (w x)), ?_, ?_⟩
  case refine_2 =>
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨x⟩
    apply ULift.ext
    change ZMod.castHom k (ZMod m) (cyclicInclusion n m x) = n • x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [cyclicInclusion_intCast, map_intCast, Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_) ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · intro x hx
    obtain ⟨a, ha⟩ := (cyclicInclusion_exact n m x.down).mp (congrArg ULift.down hx)
    exact ⟨ULift.up a, congrArg ULift.up ha⟩
  · intro x y hxy
    exact ULift.ext (cyclicInclusion_injective hn m (congrArg ULift.down hxy))
  · intro x
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective h x.down
    exact ⟨ULift.up a, congrArg ULift.up ha⟩

/-- Reduction from any level to a lower one, including equal levels. -/
def ellPowerTruncation (ℓ : ℕ) {a b : ℕ} (h : a ≤ b) :
    ellPowerCoefficients.{u} ℓ b ⟶ ellPowerCoefficients ℓ a :=
  cyclicReduction (pow_dvd_pow ℓ (Nat.succ_le_succ h))

/-- In the short exact sequence of cyclic groups of orders `ℓ^(b+1)`,
`ℓ^(c+1)`, `ℓ^(a+1)`, reducing the inclusion to the source level
gives multiplication by `ℓ^(a+1)`. -/
theorem ellPowerTruncation_shortExact {ℓ : ℕ} (hℓ : 0 < ℓ) {a b c : ℕ}
    (h : a ≤ c) (k : b ≤ c) (e : c + 1 = a + 1 + (b + 1)) :
    ∃ j : ellPowerCoefficients.{u} ℓ b ⟶ ellPowerCoefficients ℓ c,
      ∃ w : j ≫ ellPowerTruncation ℓ h = 0,
        (ShortComplex.mk j _ w).ShortExact ∧
          j ≫ ellPowerTruncation ℓ k = ℓ ^ (a + 1) • 𝟙 _ :=
  cyclicReduction_shortExact (pow_pos hℓ (a + 1)) (pow_dvd_pow ℓ (Nat.succ_le_succ h))
    (pow_dvd_pow ℓ (Nat.succ_le_succ k)) ((congrArg (ℓ ^ ·) e).trans (pow_add _ _ _))

/-- The kernel of reduction from level `r + 1` to level `r` is a copy of
the original level-zero coefficient group. -/
theorem ellPowerReduction_shortExact {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ) :
    ∃ j : ellPowerCoefficients.{u} ℓ 0 ⟶ ellPowerCoefficients ℓ (r + 1),
      ∃ w : j ≫ AddCommGrpCat.ofHom (ellPowerReduction ℓ r) = 0,
        (ShortComplex.mk j (AddCommGrpCat.ofHom (ellPowerReduction ℓ r)) w).ShortExact := by
  obtain ⟨j, w, hs, _⟩ := ellPowerTruncation_shortExact.{u} hℓ
    (Nat.le_succ r) (Nat.zero_le (r + 1)) rfl
  exact ⟨j, w, hs⟩

end EtaleCohomology.Classical
