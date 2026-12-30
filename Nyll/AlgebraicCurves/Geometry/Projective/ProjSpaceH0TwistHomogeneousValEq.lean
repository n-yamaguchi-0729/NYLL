/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceTwistObjTopResEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceMemGradeHomogeneousApplyEq

/-! # Graded representatives of Čech sections and polynomial generation -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_twistFamily_of_H0
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom φ]
    (m : ℕ) (z : (twist (φ ≫ ProjSpace.π A n) φ m).H0 (stdCoverPullback φ)) :
    ∃ x : twistGrade φ (φ ≫ ProjSpace.π A n) m,
      ∀ (s : (stdCoverPullback φ).Idx 0) (i : Fin (n + 1)),
        (z.val s).val i =
          rO (inf_le_inf_right (pullbackChart φ i)
            (le_top : (stdCoverPullback φ).inter s ≤ ⊤)) (x.val m i) := by
  obtain ⟨g, hg⟩ := exists_twistObj_top_forall_res_eq_of_mem_H0_twist φ m z.val z.property
  let e := twistGradeEquiv φ (φ ≫ ProjSpace.π A n) (Int.natCast_nonneg m)
  obtain ⟨x, hx⟩ := e.surjective g
  refine ⟨x, fun s i => ?_⟩
  rw [← hg s, ← hx]
  rfl

theorem exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] :
    ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
      ∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι),
        ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
          ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (j : Fin (n + 1)),
            (c s).val j =
              rO
                (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι
                  j ≤ ProjSpace.pullbackChart ι j)
                ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                  (MvPolynomial.X j)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                (MvPolynomial.X j)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X j ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow j d)⟩
                    den_mem := ⟨d, rfl⟩ }))) := by
  obtain ⟨N, gen⟩ :=
    exists_forall_mem_grade_exists_isHomogeneous_forall_apply_eq_of_isClosedImmersion ι
  refine ⟨N, fun d hd c hc => ?_⟩
  obtain ⟨x, rep⟩ := exists_twistFamily_of_H0 ι d ⟨c, hc⟩
  obtain ⟨P, hom, val⟩ := gen d hd x.val x.property
  refine ⟨P, hom, fun s j => ?_⟩
  exact (rep s j).trans (by erw [val j, rO_rO])

end AlgebraicGeometry.ProjSpace
