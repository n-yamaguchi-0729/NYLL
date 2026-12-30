/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf

/-! # The projective ideal sheaf of the homogeneous core -/

@[expose] public section

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

open MvPolynomial AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

section

variable {n : ℕ} {A : Type*} [CommRing A]

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) A

/-- A change of index from the grading convention of Stacks to ordinary total degree. -/
theorem coordinateFraction_eq (i : Fin (n + 1)) (d : ℕ) (G : 𝒜 (d • (1 : ℕ)))
    (h : G.val ∈ 𝒜 d) :
    chartFraction 𝒜 (X_mem_one A n i) d G =
      Proj.awayToSection 𝒜 (X i) (HomogeneousChartSections.frac d ⟨G.val, h⟩ i) := by
  apply congrArg (Proj.awayToSection 𝒜 (X i))
  apply HomogeneousLocalization.val_injective
  rfl

theorem coordinateIdeal_eq (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (i : Fin (n + 1)) :
    (homogeneousIdealSheaf 𝒜 (I.homogeneousCore 𝒜)).ideal
      ⟨Proj.basicOpen 𝒜 (X i), Proj.isAffineOpen_basicOpen 𝒜 (X i) (X_mem_one A n i) one_pos⟩ =
      Ideal.span {s | ∃ (d : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hg : G.IsHomogeneous d),
        G ∈ I ∧ s = Proj.awayToSection 𝒜 (X i)
          (HomogeneousChartSections.frac d
            ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hg⟩ i)} := by
  rw [homogeneousIdealSheaf_ideal_basicOpen (hf := X_mem_one A n i) (hd := one_pos)]
  apply congrArg Ideal.span
  ext s
  constructor
  · rintro ⟨d, G, mem, rfl⟩
    have h : G.val ∈ 𝒜 d := by simpa only [smul_eq_mul, mul_one] using G.property
    exact ⟨d, G.val, (MvPolynomial.mem_homogeneousSubmodule d _).mp h,
      Ideal.toIdeal_homogeneousCore_le 𝒜 I mem, coordinateFraction_eq i d G h⟩
  · rintro ⟨d, G, hg, mem, rfl⟩
    have h := (MvPolynomial.mem_homogeneousSubmodule d G).mpr hg
    let b : 𝒜 (d • (1 : ℕ)) := ⟨G, by simpa only [smul_eq_mul, mul_one] using h⟩
    exact ⟨d, b, Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, h⟩ mem,
      (coordinateFraction_eq i d b h).symm⟩

end

theorem exists_idealSheafData_ideal_basicOpen_eq_span
    (n : ℕ) (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A)) :
    ∃ 𝓘 : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)).IdealSheafData,
      ∀ i : Fin (n + 1),
        𝓘.ideal ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i),
          Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i)
            (X_mem_one A n i) one_pos⟩ =
        Ideal.span { s | ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          F ∈ I ∧
          s = (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              (HomogeneousLocalization.mk
                { deg := d
                  num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                  den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                    (MvPolynomial.isHomogeneous_X_pow i d)⟩
                  den_mem := ⟨d, rfl⟩ }) } := by
  let grading := homogeneousSubmodule (Fin (n + 1)) A
  exact ⟨homogeneousIdealSheaf grading (I.homogeneousCore grading), coordinateIdeal_eq I⟩

end AlgebraicGeometry.ProjSpace
