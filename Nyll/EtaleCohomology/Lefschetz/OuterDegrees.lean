/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.RationalPoincare
public import Nyll.EtaleCohomology.Lefschetz.DivisorTrace
public import Nyll.EtaleCohomology.Lefschetz.HyperplaneInduction
public import Nyll.EtaleCohomology.Lefschetz.Weak

/-!
# Reduction in the outer degrees

A smooth divisor with affine complement identifies the lower degrees by
weak Lefschetz. The adjoint Gysin map identifies their dual degrees.
This removes one cup product and one dimension at each step.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ p)]
    (η : rationalEllAdicCohomology ℓ X 2)
    (U : X.Opens) (hu : Set.range U.ι.base = (Set.range j.base)ᶜ)
    (hη : η ≠ 0) (hs : rationalEllAdicCohomologyPullback ℓ U.ι 2 η = 0)

include hℓ p hu hη hs

variable (ha : IsAffineOpen U)

include ha

/-- Away from the middle degree of a smooth divisor with affine complement,
the two consecutive Hard Lefschetz statements are equivalent. -/
theorem bijective_lefschetzMap_succ_iff_of_smooth_divisor (i : ℕ) (hi : i ≤ m) (hi' : 0 < i) :
    Function.Bijective (lefschetzMap η (m + 1) (i + 1) (by omega)) ↔
      Function.Bijective (lefschetzMap (rationalEllAdicCohomologyPullback ℓ j 2 η) m i hi) := by
  let a := m - i
  let b := a + 2 * i
  have hab : a + b = 2 * m := by dsimp [a, b]; omega
  obtain ⟨v, P, g, hv, hP, hadj, hclass⟩ :=
    exists_gysin_of_smooth_divisor hℓ p m j η U hu hη hs a b hab
  let Q := (tracePairing Y ℓ v hab).flip
  have : Q.IsPerfPair := (isPerfPair_tracePairing_of_smooth_proper hℓ (j ≫ p) m v hv hab).flip
  have hw (r : ℕ) : Function.Bijective (finiteLevelCohomologyPullback ℓ j r a) := by
    have w := weakLefschetz_finiteLevel_of_affineComplement hℓ p m j U ha hu r
    have hlt : a < m := Nat.sub_lt (lt_of_lt_of_le hi' hi) hi'
    exact ⟨w.1 a hlt.le, w.2 a hlt⟩
  have step := bijective_cupPower_succ_iff_of_weak j η a i g P Q hw hadj hclass
  have shift : Function.Bijective (cupPower η (m + 1 - (i + 1)) (i + 1)) ↔
      Function.Bijective (cupPower η a (i + 1)) :=
    iff_of_eq (congrArg (fun d => Function.Bijective (cupPower η d (i + 1)))
      (Nat.add_sub_add_right m 1 i))
  exact (bijective_lefschetzMap_iff η (m + 1) (i + 1) (by omega)).trans
    (shift.trans (step.trans (bijective_lefschetzMap_iff _ m i hi).symm))

end EtaleCohomology.Lefschetz
