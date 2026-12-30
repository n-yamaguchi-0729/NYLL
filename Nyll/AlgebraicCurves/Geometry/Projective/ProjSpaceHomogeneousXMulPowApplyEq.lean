/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceIdealSheafDataIdealBasicOpenEqSpan

/-! # Polynomial representatives after a coordinate shift -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl rO_rO)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

universe u

open CategoryTheory MvPolynomial AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

open HomogeneousChartSections

/-- Clear discrepancies between two chart families whose restrictions agree along one chart. -/
theorem clearOverlapDifferences {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (j : Fin (n + 1)) (v w : ∀ i, Γ(Z, pullbackChart ι i))
    (agree : ∀ i, rO (pullbackOverlap_le_left ι i j) (v i) =
      rO (pullbackOverlap_le_left ι i j) (w i)) :
    ∃ r : ℕ, ∀ i, frameUnit ι i j ^ r * v i = frameUnit ι i j ^ r * w i := by
  have vanish (i : Fin (n + 1)) := exists_pow_mul_eq_zero ι i j (v i - w i)
    (by rw [map_sub, agree, sub_self])
  choose k hk using vanish
  refine ⟨Finset.univ.sup k, fun i => ?_⟩
  have bound : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le bound
  rw [← sub_eq_zero, ← mul_sub, hr, add_comm (k i), pow_add, mul_assoc, hk, mul_zero]

theorem exists_isHomogeneous_forall_xMul_pow_apply_eq_of_isClosedImmersion
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (e : ℕ) (m : ProjSpace.twistFam (ι ≫ ProjSpace.π A n) ι)
    (hm : m ∈ (ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).grade (e : ℤ)) (j : Fin (n +
      1)) :
    ∃ (k : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous (e + k)),
      ∀ i : Fin (n + 1),
        (((ProjSpace.twistGradedModule ι (ι ≫ ProjSpace.π A n)).xMul j ^ k) m) ((e + k : ℕ) : ℤ) i =
          rO
            (inf_le_right : (⊤ : Z.Opens) ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι
              i)
            ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
              (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := e + k
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule (e + k) F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ (e + k), (MvPolynomial.mem_homogeneousSubmodule (e +
                      k) _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i (e + k))⟩
                    den_mem := ⟨e + k, rfl⟩ }))) := by
  let grading := homogeneousSubmodule (Fin (n + 1)) A
  let back (i : Fin (n + 1)) : pullbackChart ι i ≤ (⊤ : Z.Opens) ⊓ pullbackChart ι i :=
    le_inf le_top le_rfl
  let v (i : Fin (n + 1)) := rO (back i) (m e i)
  obtain ⟨s, hs⟩ := ι.app_surjective (Proj.basicOpen grading (X j))
    (Proj.isAffineOpen_basicOpen grading (X j) (X_mem_one A n j) one_pos) (v j)
  obtain ⟨a, b, rfl⟩ := exists_chartFraction_eq grading (X_mem_one A n j) one_pos s
  have hb : b.val ∈ grading a := by simpa only [smul_eq_mul, mul_one] using b.property
  let p : grading a := ⟨b.val, hb⟩
  let w (i : Fin (n + 1)) := pullAway ι i (frac a p i)
  have base : w j = v j := by
    rw [coordinateFraction_eq j a b hb] at hs
    exact hs
  have compatible : TwistCompat ι e ⊤ (m e) := by
    simpa only [Int.toNat_natCast] using! hm.2.2 (Int.natCast_nonneg e)
  have agreement (i : Fin (n + 1)) :
      rO (pullbackOverlap_le_left ι i j) (frameUnit ι i j ^ a * v i) =
      rO (pullbackOverlap_le_left ι i j) (frameUnit ι i j ^ e * w i) := by
    have tr := congrArg (rO
      (le_inf ((pullbackOverlap_le_left ι i j).trans (back i)) (pullbackOverlap_le_right ι i j)))
      (compatible i j)
    have tw := restrictFun_pullAway_frac ι a p i j
    change rO (pullbackOverlap_le_left ι i j) (w i) =
      rO (pullbackOverlap_le_left ι i j) (frameUnit ι i j) ^ a *
        rO (pullbackOverlap_le_right ι i j) (w j) at tw
    rw [base] at tw
    simp only [v, map_mul, map_pow, rO_rO] at tr tw ⊢
    rw [tw, tr, mul_left_comm]
  obtain ⟨r, hr⟩ := clearOverlapDifferences ι j (fun i => frameUnit ι i j ^ a * v i)
    (fun i => frameUnit ι i j ^ e * w i) agreement
  have idx : a + (r + e) = e + (r + a) := by omega
  have hf : (X j ^ (r + e) * p.val).IsHomogeneous (e + (r + a)) := by
    rw [← idx, Nat.add_comm a]
    exact (isHomogeneous_X_pow j (r + e)).mul
      ((MvPolynomial.mem_homogeneousSubmodule a _).mp p.property)
  refine ⟨r + a, _, hf, fun i => ?_⟩
  have eq := hr i
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at eq
  unfold w at eq
  rw [frameUnit_pow_mul_pullAway_frac, frac_congr idx] at eq
  have recovers : ∀ z : Γ(Z, (⊤ : Z.Opens) ⊓ pullbackChart ι i),
      rO (inf_le_right : (⊤ : Z.Opens) ⊓ pullbackChart ι i ≤ pullbackChart ι i)
        (rO (back i) z) = z := by
    intro z
    rw [rO_rO, rO_refl]
  have final := congrArg (rO
    (inf_le_right : (⊤ : Z.Opens) ⊓ pullbackChart ι i ≤ pullbackChart ι i)) eq
  unfold v at final
  rw [map_mul, map_pow, recovers] at final
  rw [xMul_pow_apply, Nat.cast_add e, add_sub_cancel_right]
  exact final

end AlgebraicGeometry.ProjSpace
