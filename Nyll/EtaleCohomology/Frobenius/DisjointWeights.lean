/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.WeightSeparation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusPoincarePairing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyRootsExact
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Separation by Weil weights

A common divisor of two characteristic polynomials would give a common
complex eigenvalue after extending scalars. Uniqueness of the weight
then excludes an equivariant boundary from smaller to larger weights.
-/

public section

open Polynomial Stacks.EtaleCohomology

namespace EtaleCohomology

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {q : ℕ} {ι : K →+* ℂ} {i j : ℤ} {F : Module.End K A} {G : Module.End K B}

/-- The mixed bound and a strictly larger pure weight separate the two
characteristic polynomials over the original coefficient field. -/
theorem isCoprime_charpoly_of_norm_bounds (hq : 1 < q) (hij : i < j)
    (hF : IsCharpolyNormMixedOfWeightLE q ι i F)
    (hG : ∀ z : ℂ, (G.charpoly.map ι).IsRoot z → ‖z‖ = (q : ℝ) ^ ((j : ℝ) / 2)) :
    IsCoprime F.charpoly G.charpoly := by
  classical
  rw [← Polynomial.isCoprime_map ι, ← EuclideanDomain.gcd_isUnit_iff,
    Polynomial.isUnit_iff_degree_eq_zero]
  by_contra h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
  obtain ⟨hf, hg⟩ := Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hz
  obtain ⟨w, hw, hwz⟩ := hF z hf
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hlt : (w : ℝ) < (j : ℝ) := by exact_mod_cast lt_of_le_of_lt hw hij
  have ha := Real.rpow_lt_rpow_of_exponent_lt hq'
    (div_lt_div_of_pos_right hlt (by norm_num : (0 : ℝ) < 2))
  exact ha.ne (hwz.symm.trans (hG z hg))

/-- Weight separation for the algebraic Weil numbers in ordinary cohomology. -/
theorem isCoprime_charpoly_of_weights (hq : 1 < q) (hij : i < j)
    (hF : IsCharpolyMixedOfWeightLE q ι i F) (hG : IsCharpolyPureOfWeight q ι j G) :
    IsCoprime F.charpoly G.charpoly :=
  isCoprime_charpoly_of_norm_bounds hq hij hF.isCharpolyNormMixedOfWeightLE
    (fun z hz => (hG z hz).norm_eq)

/-- In particular the boundary of degrees one and two on a smooth curve
vanishes as soon as its source has weights at most one and its target
is pure of weight two. -/
theorem curve_boundary_eq_zero (hq : 1 < q)
    (hF : IsCharpolyMixedOfWeightLE q ι 1 F) (hG : IsCharpolyPureOfWeight q ι 2 G)
    (δ : A →ₗ[K] B) (he : ∀ x, δ (F x) = G (δ x)) :
    δ = 0 :=
  eq_zero_of_intertwining_coprime_charpoly F G δ he
    (isCoprime_charpoly_of_weights hq (by decide) hF hG)

end EtaleCohomology
