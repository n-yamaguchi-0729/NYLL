/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceH0TwistHomogeneous
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceFiniteProjectiveH0Twist

/-! # Kernels and ranges in projective space after base change -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

/-! # Cohomology of the graded ideal of a Hilbert point after base change -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct
open AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

open ChartSectionsBaseChange HomogeneousSectionsH0 in
theorem ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback
    {A₀ : Type u} [CommRing A₀] {n : ℕ} {Z₀ : Scheme.{u}}
    (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)) [IsClosedImmersion ι₀]
    (K : Type u) [Field K] [Algebra A₀ K] {ZK : Scheme.{u}}
    (ιK : ZK ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ιK]
    (e : ZK ⟶ Z₀)
    (hpb : IsPullback e (ιK ≫ ProjSpace.π K n) (ι₀ ≫ ProjSpace.π A₀ n) (Spec.map (CommRingCat.ofHom
      (algebraMap A₀ K))))
    (hcomp : e ≫ ι₀ = ιK ≫ ProjSpace.map A₀ K n) (d : ℕ)
    (Θ₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d) →ₗ[A₀] (ProjSpace.twist (ι₀ ≫
      ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) 0)
    (hΘ₀ : ∀ (F : MvPolynomial (Fin (n + 1)) A₀) (hF : F.IsHomogeneous d) (s :
      (ProjSpace.stdCoverPullback ι₀).Idx 0) (i : Fin (n + 1)),
      (Θ₀ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        rO
          (inf_le_right : (ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ i ≤
            ProjSpace.pullbackChart ι₀ i)
          ((ι₀.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)
            (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)
                  (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (h : ℕ → ℕ) (q : Point K n h)
    (hq : ∀ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
      (F ∈ q.I ↔ ∀ i : Fin (n + 1), ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule
        (Fin (n + 1)) K) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                  (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))) = 0))
    (ha : ∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).HSucc
      (ProjSpace.stdCoverPullback ιK) i))
    (hb : ∀ c ∈ (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK),
      ∃ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
        ∀ (s : (ProjSpace.stdCoverPullback ιK).Idx 0) (i : Fin (n + 1)),
          (c s).val i =
            rO
              (inf_le_right : (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK
                i ≤ ProjSpace.pullbackChart ιK i)
              ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                  (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))) :
    (∀ i : ℕ, LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
      (ProjSpace.stdCoverPullback ι₀) (i + 1)).baseChange K) ≤
      LinearMap.range (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
        (ProjSpace.stdCoverPullback ι₀) i).baseChange K)) ∧
    LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback
      ι₀) 0).baseChange K) ≤ LinearMap.range (Θ₀.baseChange K) ∧
    Module.finrank K (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
      (ProjSpace.stdCoverPullback ι₀) 0).baseChange K)) = h d := by
  obtain ⟨E, commute, charts⟩ :=
    exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι₀ K ιK e hpb hcomp d
  let T := twist (ιK ≫ ProjSpace.π K n) ιK d
  let S := stdCoverPullback ιK
  let H := T.H0 S
  let transport := LinearEquiv.ofSubmodules (E 0) _ _ (transportCycles (E 0) (E 1) (commute 0))
  obtain ⟨eval, formula, _⟩ := exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ιK d
  obtain ⟨θ, values⟩ := exists_theta_of_section_map ιK d eval formula
  have onto : Function.Surjective θ := by
    rintro ⟨y, hy⟩
    obtain ⟨F, hF, rep⟩ := hb y hy
    refine ⟨⟨F, (mem_homogeneousSubmodule d _).mpr hF⟩, Subtype.ext ?_⟩
    funext s
    apply twistObj.ext
    funext j
    exact (values _ s j).trans (rep s j).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    let y : LinearMap.ker (T.d S (i + 1)) :=
      LinearEquiv.ofSubmodules (E (i + 1)) _ _
        (transportCycles (E (i + 1)) (E (i + 2)) (commute (i + 1))) ⟨x, hx⟩
    have vanishes : (Submodule.Quotient.mk y : T.HSucc S i) = 0 :=
      (ha i).elim _ _
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp vanishes
    refine ⟨(E i).symm z, (E (i + 1)).injective ?_⟩
    have square := LinearMap.congr_fun (commute i) ((E i).symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at square
    exact square.trans hz
  · intro x hx
    obtain ⟨F, hF⟩ := onto (transport ⟨x, hx⟩)
    let sections := H.subtype ∘ₗ θ
    have result : sections F = E 0 x := congrArg Subtype.val hF
    have compatible : ∀ P : ↥(homogeneousSubmodule (Fin (n + 1)) A₀ d),
        E 0 (1 ⊗ₜ[A₀] Θ₀ P) = sections ⟨MvPolynomial.map (algebraMap A₀ K) P.val,
          (mem_homogeneousSubmodule d _).mpr ((isHomogeneous_of_mem d P).map _)⟩ := by
      intro P
      funext s
      apply twistObj.ext
      funext j
      have v : S.inter s ⊓ pullbackChart ιK j ≤ e ⁻¹ᵁ pullbackChart ι₀ j := by
        rw [preimage_pullbackChart ι₀ K ιK e hcomp j]
        exact inf_le_right
      have w : S.inter s ⊓ pullbackChart ιK j ≤
          e ⁻¹ᵁ ((stdCoverPullback ι₀).inter s ⊓ pullbackChart ι₀ j) :=
        le_inf (inf_le_left.trans (preimage_inter ι₀ K ιK e hcomp s).ge) v
      rw [charts 0 _ s j w, hΘ₀ P.val (isHomogeneous_of_mem d P) s j]
      refine (restrictFun_app_eq e _ w v _).trans ?_
      refine (restrictFun_app_pullAway ι₀ K ιK e hcomp j _ v inf_le_right).trans ?_
      rw [toB_mkDeg K j d P.val (isHomogeneous_of_mem d P)]
      exact (values ⟨MvPolynomial.map (algebraMap A₀ K) P.val,
        (mem_homogeneousSubmodule d _).mpr ((isHomogeneous_of_mem d P).map _)⟩ s j).symm
    obtain ⟨z, hz⟩ := liftForms Θ₀ sections (E 0) compatible F.val (isHomogeneous_of_mem d F)
    exact ⟨z, (E 0).injective (hz.trans result)⟩
  · have kernel : LinearMap.ker θ =
        Submodule.comap (homogeneousSubmodule (Fin (n + 1)) K d).subtype
          (q.I.restrictScalars K) := by
      ext F
      rw [LinearMap.mem_ker, theta_eq_zero_iff θ values F]
      exact (hq F.val (isHomogeneous_of_mem d F)).symm
    have dim : Module.finrank K (LinearMap.range θ) = Module.finrank K (piece q.I d) :=
      (θ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ kernel)).finrank_eq
    rw [LinearMap.range_eq_top.mpr onto, finrank_top] at dim
    have := q.finite_piece d
    have := q.projective_piece d
    have rank := q.rankAtStalk_piece d ⟨(⊥ : Ideal K), Ideal.isPrime_bot⟩
    rw [Module.rankAtStalk_eq_finrank_of_free] at rank
    exact transport.finrank_eq.trans (dim.trans rank)

end AlgebraicGeometry.ProjSpace
