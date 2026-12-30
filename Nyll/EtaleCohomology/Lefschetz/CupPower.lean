/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicCupPullback
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Iterated Lefschetz operators on rational étale cohomology

Use the degree-two class in the geometric coordinates of `rationalEllAdicCup`.
In degree `a` the `i`-fold operator lands in degree `a + 2 * i`. This indexing
keeps the successor and the factorization through a hyperplane free of casts.
See Deligne, *La conjecture de Weil II*, proof of 4.1.1.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- Iterate maps of degree two in a graded module, starting at degree `a`. -/
def iterateTwo {K : Type*} [Field K] (H : ℕ → ModuleCat.{u} K)
    (L : ∀ i, H i →ₗ[K] H (i + 2)) (a : ℕ) :
    (i : ℕ) → H a →ₗ[K] H (a + 2 * i)
  | 0 => LinearMap.id
  | i + 1 => (L (a + 2 * i)).comp (iterateTwo H L a i)

/-- Iterated right cup product with a geometric cohomology class of degree two. -/
def cupPower (η : rationalEllAdicCohomology ℓ X 2) (a i : ℕ) :
    rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (a + 2 * i) :=
  iterateTwo (rationalEllAdicCohomology ℓ X)
    (fun b => (rationalEllAdicCup X ℓ b 2 (b + 2) rfl).flip η) a i

variable (η : rationalEllAdicCohomology ℓ X 2) (a i : ℕ)

/-- The exponent-zero operator is the identity, including in dimension zero. -/
@[simp] theorem cupPower_zero_apply (x : rationalEllAdicCohomology ℓ X a) :
    cupPower η a 0 x = x := rfl

/-- One more application of the Lefschetz operator. -/
theorem cupPower_succ_apply (x : rationalEllAdicCohomology ℓ X a) :
    cupPower η a (i + 1) x =
      rationalEllAdicCup X ℓ (a + 2 * i) 2 (a + 2 * (i + 1)) rfl
        (cupPower η a i x) η := rfl

/-- Pullback intertwines the iterated operators, with the class also pulled back. -/
theorem pullback_cupPower (j : Y ⟶ X) (x : rationalEllAdicCohomology ℓ X a) :
    rationalEllAdicCohomologyPullback ℓ j (a + 2 * i) (cupPower η a i x) =
      cupPower (rationalEllAdicCohomologyPullback ℓ j 2 η) a i
        (rationalEllAdicCohomologyPullback ℓ j a x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cupPower_succ_apply, rationalEllAdicCohomologyPullback_cup, ih, cupPower_succ_apply]

/-- The iterated operator is homogeneous of degree `i` in the class. -/
theorem cupPower_smul (c : ℚ_[ℓ]) (x : rationalEllAdicCohomology ℓ X a) :
    cupPower (c • η) a i x = c ^ i • cupPower η a i x := by
  induction i with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ i ih =>
    rw [cupPower_succ_apply, ih, cupPower_succ_apply, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, pow_succ']

/-- Passing to a nonzero multiple of the class preserves the Lefschetz assertion. -/
theorem bijective_cupPower_smul_iff (c : ℚ_[ℓ]) (hc : c ≠ 0) :
    Function.Bijective (cupPower (c • η) a i) ↔ Function.Bijective (cupPower η a i) := by
  have h : ⇑(cupPower (c • η) a i) =
      (fun y => c ^ i • y) ∘ (cupPower η a i) := funext (cupPower_smul η a i c)
  rw [h]
  exact Function.Bijective.of_comp_iff' (IsUnit.smul_bijective (isUnit_iff_ne_zero.mpr
    (pow_ne_zero i hc))) _

/-- Restriction, the operator on the section, and Gysin give the next operator on `X`.
Only the one-step self-intersection identity in degree `a + 2 * i` is needed. -/
theorem cupPower_succ_eq_gysin_comp (j : Y ⟶ X)
    (g : rationalEllAdicCohomology ℓ Y (a + 2 * i) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X (a + 2 * (i + 1)))
    (h : ∀ x, g (rationalEllAdicCohomologyPullback ℓ j (a + 2 * i) x) =
      rationalEllAdicCup X ℓ (a + 2 * i) 2 (a + 2 * (i + 1)) rfl x η) :
    cupPower η a (i + 1) =
      g.comp ((cupPower (rationalEllAdicCohomologyPullback ℓ j 2 η) a i).comp
        (rationalEllAdicCohomologyPullback ℓ j a)) := by
  refine LinearMap.ext fun x => ?_
  rw [cupPower_succ_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← pullback_cupPower, h]

/-- The geometric Lefschetz map in the usual degrees, after choosing coordinates
for the Tate line. The hypothesis prevents truncation of the source degree. -/
def lefschetzMap (n i : ℕ) (hi : i ≤ n) :
    rationalEllAdicCohomology ℓ X (n - i) →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (n + i) :=
  (LinearEquiv.cast (R := ℚ_[ℓ]) (M := fun d => ↥(rationalEllAdicCohomology ℓ X d))
    (show n - i + 2 * i = n + i by omega)).toLinearMap.comp (cupPower η (n - i) i)

/-- Reindexing the target does not change bijectivity. -/
theorem bijective_lefschetzMap_iff (n i : ℕ) (hi : i ≤ n) :
    Function.Bijective (lefschetzMap η n i hi) ↔
      Function.Bijective (cupPower η (n - i) i) :=
  Function.Bijective.of_comp_iff'
    (LinearEquiv.cast (R := ℚ_[ℓ]) (M := fun d => ↥(rationalEllAdicCohomology ℓ X d))
      (show n - i + 2 * i = n + i by omega)).bijective _

/-- The middle cohomology of any scheme satisfies the exponent-zero assertion. -/
theorem bijective_lefschetzMap_zero (n : ℕ) :
    Function.Bijective (lefschetzMap η n 0 (Nat.zero_le n)) :=
  (bijective_lefschetzMap_iff η n 0 _).mpr Function.bijective_id

/-- A positive tensor power multiplies the degree-two class by a positive integer.
After rationalization, this preserves bijectivity even for multiples of ℓ. -/
theorem bijective_lefschetzMap_nsmul_iff (n i : ℕ) (hi : i ≤ n) (d : ℕ) (hd : 0 < d) :
    Function.Bijective (lefschetzMap (d • η) n i hi) ↔
      Function.Bijective (lefschetzMap η n i hi) := by
  rw [bijective_lefschetzMap_iff, bijective_lefschetzMap_iff, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]
  exact bijective_cupPower_smul_iff η _ i _ (Nat.cast_ne_zero.mpr hd.ne')

end EtaleCohomology.Lefschetz
