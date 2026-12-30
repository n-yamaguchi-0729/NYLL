/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceIdealSheafDataIdealBasicOpenEqSpan

/-! # Coordinate saturation via the Stacks chart membership criterion -/

@[expose] public section

open MvPolynomial AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

open HomogeneousChartSections

theorem awayToSection_mk_mem_span_iff_exists_X_pow_mul_mem
    (n : ℕ) (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d) :
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
      (HomogeneousLocalization.mk
        { deg := d
          num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
          den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (MvPolynomial.isHomogeneous_X_pow i d)⟩
          den_mem := ⟨d, rfl⟩ }) ∈
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                    (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } ↔
      ∃ N : ℕ, X i ^ N * F ∈ I := by
  let grading := homogeneousSubmodule (Fin (n + 1)) A
  have h := (mem_homogeneousSubmodule d F).mpr hF
  let b : grading (d • (1 : ℕ)) := ⟨F, by simpa only [smul_eq_mul, mul_one] using h⟩
  have test := chartFraction_mem_homogeneousIdealSheaf_iff grading (I.homogeneousCore grading)
    (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one A n i) one_pos d b
  rw [coordinateFraction_eq i d b h, coordinateIdeal_eq] at test
  refine test.trans (exists_congr fun t => ?_)
  have ht := (MvPolynomial.mem_homogeneousSubmodule (t + d) _).mpr
    ((isHomogeneous_X_pow i t).mul hF)
  exact ⟨fun mem => Ideal.toIdeal_homogeneousCore_le grading I mem,
    fun mem => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t + d, ht⟩ mem⟩

end AlgebraicGeometry.ProjSpace
