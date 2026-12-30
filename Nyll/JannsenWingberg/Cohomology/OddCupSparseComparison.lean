/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTwistedUnit

/-! # Comparing the auxiliary kernel with the sparse skew coefficient -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {R G : Type*} [CommRing R] [Group G]

private theorem star_pow (η : G →* Rˣ) (x : R[G]) (j : ℕ) :
    twistedGroupAlgebraStar η (x ^ j) = (twistedGroupAlgebraStar η x) ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero, MonoidAlgebra.one_def, twistedGroupAlgebraStar_single,
      inv_one, map_one, Units.val_one, mul_one]
  | succ j ih =>
    rw [pow_succ x j, twistedGroupAlgebraStar_mul, ih, pow_succ']

/-- The weighted determinant kernel of the four auxiliary terms is the sparse
skew coefficient with the inverse character values as its four scalars. -/
theorem twistedAuxiliaryCoefficient_eq_sparse (η : G →* Rˣ) (u v w z : G)
    (n : ℕ) (r : R) (hu : u ^ n = 1) (hv : v ^ n = 1) (hr : r * (n : R) = 1) :
    let i : G →* R[G] := MonoidAlgebra.of R G
    let S := twistedGroupAlgebraStar η
    let C := twistedGroupAlgebraStar (1 : G →* Rˣ)
    let θ (g : G) := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
    let θ' (g : G) := MonoidAlgebra.single (g ^ 2) (η g : R)
    let E (g : G) := r • ∑ j ∈ Finset.range n, θ g ^ j
    let E' (g : G) := r • ∑ j ∈ Finset.range n, θ' g ^ j
    let d := i u + i v * E' u + (i w + i z) * E' v * E' u
    let δ (g : G) := i g - S (i g)
    (∀ x : R[G], E u * x = x * E u) →
    (∀ x : R[G], (E v * E u) * x = x * (E v * E u)) →
    S (C d) - C d =
      (↑(η u)⁻¹ : R) • δ u + (↑(η v)⁻¹ : R) • (δ v * E u) +
      ((↑(η w)⁻¹ : R) • δ w + (↑(η z)⁻¹ : R) • δ z) * (E v * E u) := by
  intro i S C θ θ' E E' d δ hCentral₁ hCentral₁₂
  have hTheta (g : G) : C (θ' g) = S (θ g) := by
    change twistedGroupAlgebraStar (1 : G →* Rˣ) (MonoidAlgebra.single (g ^ 2) (η g : R)) =
      twistedGroupAlgebraStar η (MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R))
    simp only [twistedGroupAlgebraStar_single, MonoidHom.one_apply, Units.val_one,
      map_pow, Units.val_pow_eq_pow_val, pow_two (η g : R)]
    rw [← mul_assoc, Units.inv_mul, one_mul, one_pow, mul_one]
  have hFix (g : G) (hg : g ^ n = 1) : S (E g) = E g :=
    twistedBasisProjector_selfAdjoint η g n r hg hr
  have hInv (g : G) (hg : g ^ n = 1) : C (E' g) = E g := by
    have hpow (j : ℕ) : C (θ' g ^ j) = S (θ g ^ j) := by
      change twistedGroupAlgebraStar (1 : G →* Rˣ) (θ' g ^ j) =
        twistedGroupAlgebraStar η (θ g ^ j)
      rw [star_pow, star_pow, hTheta]
    calc
      C (E' g) = r • ∑ j ∈ Finset.range n, C (θ' g ^ j) := by
        change C (r • ∑ j ∈ Finset.range n, θ' g ^ j) = _
        rw [map_smul, map_sum]
      _ = r • ∑ j ∈ Finset.range n, S (θ g ^ j) := by
        apply congrArg (r • ·)
        exact Finset.sum_congr rfl fun j _ => hpow j
      _ = S (E g) := by
        change _ = S (r • ∑ j ∈ Finset.range n, θ g ^ j)
        rw [map_smul, map_sum]
      _ = E g := hFix g hg
  have hOrd : C d = C (i u) + C (i v) * E u + (C (i w) + C (i z)) * (E v * E u) := by
    change twistedGroupAlgebraStar (1 : G →* Rˣ)
      (i u + i v * E' u + (i w + i z) * E' v * E' u) = _
    simp only [map_add, twistedGroupAlgebraStar_mul]
    change C (i u) + C (E' u) * C (i v) +
        C (E' u) * (C (E' v) * (C (i w) + C (i z))) = _
    rw [hInv u hu, hInv v hv, hCentral₁ (C (i v)), ← mul_assoc (E u) (E v),
      hCentral₁ (E v), hCentral₁₂]
  have hAdj : S (C d) = S (C (i u)) + S (C (i v)) * E u +
      (S (C (i w)) + S (C (i z))) * (E v * E u) := by
    rw [hOrd]
    change twistedGroupAlgebraStar η
      (C (i u) + C (i v) * E u + (C (i w) + C (i z)) * (E v * E u)) = _
    simp only [map_add, twistedGroupAlgebraStar_mul]
    change S (C (i u)) + S (E u) * S (C (i v)) +
      (S (E u) * S (E v)) * (S (C (i w)) + S (C (i z))) = _
    rw [hFix u hu, hFix v hv, hCentral₁ (S (C (i v))), hCentral₁ (E v), hCentral₁₂]
  have hDiff (g : G) : S (C (i g)) - C (i g) = (↑(η g)⁻¹ : R) • δ g := by
    have hC : C (i g) = MonoidAlgebra.single g⁻¹ (1 : R) := by
      change twistedGroupAlgebraStar (1 : G →* Rˣ) (MonoidAlgebra.single g 1) = _
      rw [twistedGroupAlgebraStar_single, MonoidHom.one_apply, Units.val_one, mul_one]
    have hSC : S (C (i g)) = (↑(η g)⁻¹ : R) • i g := by
      rw [hC]
      change twistedGroupAlgebraStar η (MonoidAlgebra.single g⁻¹ 1) =
        (↑(η g)⁻¹ : R) • MonoidAlgebra.single g 1
      rw [twistedGroupAlgebraStar_single, inv_inv, map_inv, one_mul,
        MonoidAlgebra.smul_single', mul_one]
    have hCW : C (i g) = (↑(η g)⁻¹ : R) • S (i g) := by
      rw [hC]
      change MonoidAlgebra.single g⁻¹ 1 =
        (↑(η g)⁻¹ : R) • twistedGroupAlgebraStar η (MonoidAlgebra.single g 1)
      rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.smul_single', Units.inv_mul]
    rw [hSC, hCW, ← smul_sub]
  calc
    S (C d) - C d = (S (C (i u)) - C (i u)) + (S (C (i v)) - C (i v)) * E u +
        ((S (C (i w)) - C (i w)) + (S (C (i z)) - C (i z))) * (E v * E u) := by
      rw [hAdj, hOrd]
      simp only [add_mul, sub_mul]
      abel
    _ = _ := by rw [hDiff, hDiff, hDiff, hDiff, Algebra.smul_mul_assoc]

end JannsenWingberg
