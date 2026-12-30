/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousSectionsH0
public import Nyll.AlgebraicCurves.Geometry.Projective.ChartSectionsBaseChange
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ext
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.ProjSpaceLinearEquivBaseChangeCochainTwist
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq

/-! # Degree-zero cocycles over a changed coefficient ring -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct
open AlgebraicGeometry.HilbertFunctor HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

private theorem tensorImage {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : S ⊗[R] M →ₗ[S] N) (W : Submodule S N)
    (onGenerators : ∀ x : M, f (1 ⊗ₜ[R] x) ∈ W) (z : S ⊗[R] M) : f z ∈ W := by
  have bound : (⊤ : Submodule S (S ⊗[R] M)) ≤ W.comap f := by
    rw [← Submodule.baseChange_top (R := R) (M := M) (A := S), Submodule.baseChange_eq_span,
      Submodule.map_coe, Submodule.top_coe, Set.image_univ]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact onGenerators x
  exact bound (show z ∈ (⊤ : Submodule S (S ⊗[R] M)) from trivial)

theorem transportCycles {S : Type u} [CommRing S]
    {M N P Q : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    (e : M ≃ₗ[S] N) (u : P ≃ₗ[S] Q) {f : M →ₗ[S] P} {g : N →ₗ[S] Q}
    (square : u.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    (LinearMap.ker f).map e.toLinearMap = LinearMap.ker g := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : u (f x) = g (e x) := LinearMap.congr_fun square x
  rw [LinearMap.mem_ker, ← hx, map_eq_zero_iff _ u.injective]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain rfl : z = x := e.injective h
    exact LinearMap.mem_ker.mp hz
  · exact fun h => ⟨x, LinearMap.mem_ker.mpr h, rfl⟩

open HomogeneousSectionsH0 ChartSectionsBaseChange in
theorem finite_projective_H0_twist_of_ker_baseChange_of_isPullback
    {A₀ : Type u} [CommRing A₀] {n : ℕ} {Z₀ : Scheme.{u}}
    (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)) [IsClosedImmersion ι₀]
    (A : Type u) [CommRing A] [Algebra A₀ A] {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (g : Z ⟶ Z₀)
    (hpb : IsPullback g (ι ≫ ProjSpace.π A n) (ι₀ ≫ ProjSpace.π A₀ n) (Spec.map (CommRingCat.ofHom
      (algebraMap A₀ A))))
    (hcomp : g ≫ ι₀ = ι ≫ ProjSpace.map A₀ A n) (d : ℕ)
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
    (r : ℕ)
    (hfin : Module.Finite A (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
      (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)))
    (hproj : Module.Projective A (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
      (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)))
    (hrank : ∀ 𝔮 : PrimeSpectrum A,
      Module.rankAtStalk (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
        (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)) 𝔮 = r)
    (hgen : LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d
      (ProjSpace.stdCoverPullback ι₀) 0).baseChange A) ≤ LinearMap.range (Θ₀.baseChange A)) :
    Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι))
      ∧
    Module.Projective A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback
      ι)) ∧
    (∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (↥((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0
      (ProjSpace.stdCoverPullback ι))) 𝔮 = r) ∧
    (∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι),
      ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
        ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
          (c s).val i =
            rO
              (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι i
                ≤ ProjSpace.pullbackChart ι i)
              ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)
                  (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))) := by
  obtain ⟨E, squares, charts⟩ :=
    exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι₀ A ι g hpb hcomp d
  let cycles := LinearEquiv.ofSubmodules (E 0) _ _ (transportCycles (E 0) (E 1) (squares 0))
  refine ⟨Module.Finite.equiv cycles, Module.Projective.of_equiv cycles,
    fun q => (congrFun (Module.rankAtStalk_eq_of_equiv cycles) q).symm.trans (hrank q), ?_⟩
  obtain ⟨sectionMap, formula, _⟩ :=
    exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ι d
  obtain ⟨θ, values⟩ := exists_theta_of_section_map ι d sectionMap formula
  let H := (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (stdCoverPullback ι)
  let image := H.subtype ∘ₗ θ
  let change := (E 0).toLinearMap ∘ₗ Θ₀.baseChange A
  have gen : ∀ x, change (1 ⊗ₜ[A₀] x) ∈ LinearMap.range image := by
    rintro ⟨F, hF⟩
    have homogeneous := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF
    let G : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) :=
      ⟨MvPolynomial.map (algebraMap A₀ A) F,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr (homogeneous.map _)⟩
    refine ⟨G, ?_⟩
    dsimp only [change, image, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.baseChange_tmul]
    funext s
    apply ProjSpace.twistObj.ext
    funext j
    have inter : (stdCoverPullback ι).inter s ⊓ pullbackChart ι j ≤
        g ⁻¹ᵁ ((stdCoverPullback ι₀).inter s ⊓ pullbackChart ι₀ j) := by
      rw [← preimage_inter ι₀ A ι g hcomp s, ← preimage_pullbackChart ι₀ A ι g hcomp j]
      exact le_rfl
    have chart : (stdCoverPullback ι).inter s ⊓ pullbackChart ι j ≤
        g ⁻¹ᵁ pullbackChart ι₀ j := by
      rw [preimage_pullbackChart ι₀ A ι g hcomp j]
      exact inf_le_right
    symm
    rw [charts 0 _ s j inter, hΘ₀ F homogeneous s j]
    refine (restrictFun_app_eq g _ inter chart _).trans ?_
    refine (restrictFun_app_pullAway ι₀ A ι g hcomp j _ chart inf_le_right).trans ?_
    rw [toB_mkDeg A j d F homogeneous]
    exact (values G s j).symm
  intro c hc
  obtain ⟨z, hz⟩ := hgen (cycles.symm ⟨c, hc⟩).property
  obtain ⟨F, eq⟩ := tensorImage change (LinearMap.range image) gen z
  have back : change z = c := by
    change E 0 (Θ₀.baseChange A z) = c
    rw [hz]
    exact congrArg Subtype.val (cycles.apply_symm_apply ⟨c, hc⟩)
  have repr : image F = c := eq.trans back
  rw [← repr]
  exact ⟨F.val, isHomogeneous_of_mem d F, values F⟩

end AlgebraicGeometry.ProjSpace
