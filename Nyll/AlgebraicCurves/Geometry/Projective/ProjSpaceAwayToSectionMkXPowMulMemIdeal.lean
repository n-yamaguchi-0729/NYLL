/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceIdealSheafDataIdealBasicOpenEqSpan

/-! # Uniform clearing of a denominator on a closed subscheme -/

@[expose] public section

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)

open CategoryTheory MvPolynomial AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

theorem exists_forall_awayToSection_mk_X_pow_mul_mem_ideal_of_mem_ideal
    (n : ℕ) (A : Type) [CommRing A] (𝓘 : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1))
      A)).IdealSheafData)
    (i : Fin (n + 1)) (a : ℕ) (H : MvPolynomial (Fin (n + 1)) A) (hH : H.IsHomogeneous a)
    (hmem : (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
      (HomogeneousLocalization.mk
        { deg := a
          num := ⟨H, (MvPolynomial.mem_homogeneousSubmodule a H).mpr hH⟩
          den := ⟨X i ^ a, (MvPolynomial.mem_homogeneousSubmodule a _).mpr
            (MvPolynomial.isHomogeneous_X_pow i a)⟩
          den_mem := ⟨a, rfl⟩ }) ∈
      𝓘.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)
            (X_mem_one A n i) one_pos⟩)
    (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∀ j : Fin (n + 1),
      (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j))
        (HomogeneousLocalization.mk
          { deg := N + a
            num := ⟨X i ^ N * H, (MvPolynomial.mem_homogeneousSubmodule (N + a) _).mpr
              ((MvPolynomial.isHomogeneous_X_pow i N).mul hH)⟩
            den := ⟨X j ^ (N + a), (MvPolynomial.mem_homogeneousSubmodule (N + a) _).mpr
              (MvPolynomial.isHomogeneous_X_pow j (N + a))⟩
            den_mem := ⟨N + a, rfl⟩ }) ∈
        𝓘.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X j)
            (X_mem_one A n j) one_pos⟩ := by
  let grading := homogeneousSubmodule (Fin (n + 1)) A
  have hh := (mem_homogeneousSubmodule a H).mpr hH
  let b : grading (a • (1 : ℕ)) := ⟨H, by simpa only [smul_eq_mul, mul_one] using hh⟩
  have vanishes : chartFraction grading (X_mem_one A n i) a b ∈
      RingHom.ker (𝓘.subschemeι.app (Proj.basicOpen grading (X i))).hom := by
    rw [coordinateFraction_eq i a b hh, 𝓘.ker_subschemeι_app
      ⟨_, Proj.isAffineOpen_basicOpen grading (X i) (X_mem_one A n i) one_pos⟩]
    exact hmem
  obtain ⟨r, hr⟩ := exists_pow_mul_mem_idealOfClosedSubscheme grading one_pos
    (fun j => X j) (X_mem_one A n)
    (Proj.iSup_basicOpen_eq_top grading _ (irrelevant_le_span_X A n))
    (X_mem_one A n i) 𝓘.subschemeι a b vanishes
  let N := N₀ + r
  have member : X i ^ N * H ∈ idealOfClosedSubscheme grading 𝓘.subschemeι := by
    unfold N
    rw [pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hr
  refine ⟨N, Nat.le_add_right _ _, fun j => ?_⟩
  have ht := (MvPolynomial.mem_homogeneousSubmodule (N + a) _).mpr
    ((isHomogeneous_X_pow i N).mul hH)
  let c : grading ((N + a) • (1 : ℕ)) :=
    ⟨X i ^ N * H, by simpa only [smul_eq_mul, mul_one] using ht⟩
  have value := projectiveSpace_chartFraction_mem_ker_app A (n + 1) 𝓘.subschemeι j (N + a) c member
  rw [coordinateFraction_eq j (N + a) c ht, 𝓘.ker_subschemeι_app
    ⟨_, Proj.isAffineOpen_basicOpen grading (X j) (X_mem_one A n j) one_pos⟩] at value
  exact value

end AlgebraicGeometry.ProjSpace
