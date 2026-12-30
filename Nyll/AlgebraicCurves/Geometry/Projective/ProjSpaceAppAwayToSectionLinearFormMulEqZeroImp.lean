/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceAwayToSectionMkXPowMulMemIdeal
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceMemMapIffAppAwayToSectionEqZero

/-! # A regular linear form stays regular on each chart -/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

open AlgebraicCurves.Geometry.Projective.Proofs
open ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux

@[expose] public section

open CategoryTheory MvPolynomial AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

theorem app_awayToSection_linearForm_mul_eq_zero_imp_of_forall_mul_mem_imp
    (n m : ℕ) (k : Type) [Field k]
    (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      [IsClosedImmersion ιk]
    (hZ : (∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin
          (n + 1)) k) (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)))
    (a : Fin (n + 1) → k)
    (hnzd : ∀ e : ℕ, m ≤ e → ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous e →
      (∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j) * f ∈ J → f ∈ J) :
    ∀ (i : Fin (n + 1)) (t : Γ(Zk, ιk ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n
      + 1)) k) (MvPolynomial.X i))),
        (ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X
          i))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨(∑ j : Fin (n + 1), MvPolynomial.C (a j) * MvPolynomial.X j),
                  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
                    MvPolynomial.isHomogeneous_C_mul_X (a j) j)⟩
                den := ⟨MvPolynomial.X i ^ 1, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                  (MvPolynomial.isHomogeneous_X_pow i 1)⟩
                den_mem := ⟨1, rfl⟩ }))) * t = 0 → t = 0 := by
  intro i t product
  let grading := homogeneousSubmodule (Fin (n + 1)) k
  let U := Proj.basicOpen grading (X i)
  have aff : IsAffineOpen U := Proj.isAffineOpen_basicOpen grading (X i) (X_mem_one k n i) one_pos
  obtain ⟨s, rfl⟩ := ιk.app_surjective U aff t
  obtain ⟨d, b, rfl⟩ := exists_chartFraction_eq grading (X_mem_one k n i) one_pos s
  have hb : b.val ∈ grading d := by simpa only [smul_eq_mul, mul_one] using b.property
  have hg := (MvPolynomial.mem_homogeneousSubmodule d _).mp hb
  let L := ∑ j : Fin (n + 1), C (a j) * X j
  have hl : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (a j) j
  let ev := (ιk.app U).hom.comp ((Proj.awayToSection grading (X i)).hom.comp
    (dehom k i).toRingHom)
  have evalHom (q : ℕ) (G : MvPolynomial (Fin (n + 1)) k) (h : G.IsHomogeneous q) :
      ev G = ιk.app U (Proj.awayToSection grading (X i)
        (HomogeneousChartSections.frac q ⟨G, (mem_homogeneousSubmodule q G).mpr h⟩ i)) :=
    congrArg (fun z => ιk.app U (Proj.awayToSection grading (X i) z)) (dehom_eq_frac i h)
  rw [coordinateFraction_eq i d b hb] at product ⊢
  have killed : ev (L * b.val) = 0 := by
    rw [map_mul, evalHom _ _ hl, evalHom _ _ hg]
    exact product
  rw [evalHom _ _ (hl.mul hg)] at killed
  obtain ⟨r, hr, allCharts⟩ := exists_forall_awayToSection_mk_X_pow_mul_mem_ideal_of_mem_ideal
    n k ιk.ker i _ _ (hl.mul hg) (by rw [Scheme.Hom.ker_apply]; exact killed) m
  have hmul := (isHomogeneous_X_pow i r).mul hg
  have mem : X i ^ r * b.val ∈ J := by
    apply hnzd (r + d) (hr.trans (Nat.le_add_right _ _)) _ hmul
    change L * (X i ^ r * b.val) ∈ J
    rw [mul_left_comm]
    apply (hZ _ (hr.trans (Nat.le_add_right _ _)) _ ((isHomogeneous_X_pow i r).mul (hl.mul hg))).mpr
    intro j
    have h := allCharts j
    rw [Scheme.Hom.ker_apply] at h
    exact h
  have hzero : ev (X i ^ r * b.val) = 0 := by
    rw [evalHom _ _ hmul]
    exact (hZ _ (hr.trans (Nat.le_add_right _ _)) _ hmul).mp mem i
  have unit : ev (X i) = 1 := by
    change ιk.app U (Proj.awayToSection grading (X i) (dehom k i (X i))) = 1
    rw [dehom_X, ratio_self, map_one, map_one]
  rw [map_mul, map_pow, unit, one_pow, one_mul, evalHom _ _ hg] at hzero
  exact hzero

end AlgebraicGeometry.ProjSpace
