/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
public import Nyll.AlgebraicCurves.Geometry.Projective.ChartSectionsBaseChange
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ext
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Affine.TensorSections
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange

/-!
# Homogeneous equations after extension of the coefficient field

Expand the coefficients in a field basis. On a standard chart the affine
tensor product identifies the components of an equation with its equations
over the original field.
-/

@[expose] public section

universe u

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct
open HomogeneousLocalization ProjSpace.ChartSectionsBaseChange ProjSpace.HomogeneousChartSections

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Geometry.Projective.Proofs
namespace ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux

open Stacks.SymmetricAway
open Stacks.AlgebraicGeometry.ProjPolyChart (chartBaseChange chartBaseChange_coeffToAway)
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace
  (awayMapX_ratio)

variable {k : Type u} [CommRing k] {n : ℕ}
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) k

/-- Set the denominator variable to one using the symmetric algebra chart. -/
noncomputable def dehom (k : Type u) [CommRing k] {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] Away (homogeneousSubmodule (Fin (n + 1)) k) (X i) :=
  toChartFull i

theorem dehom_X (i j : Fin (n + 1)) : dehom k i (X j) = ProjSpace.ratio k n i j :=
  by rw [dehom, toChartFull_X]; rfl

theorem dehom_C (i : Fin (n + 1)) (r : k) :
    dehom k i (C r) = algebraMap k (Away 𝒜 (X i)) r := (dehom k i).commutes r

theorem dehom_eq_frac (i : Fin (n + 1)) {q : ℕ} {G : MvPolynomial (Fin (n + 1)) k}
    (hG : G.IsHomogeneous q) :
    dehom k i G = frac q ⟨G, (mem_homogeneousSubmodule q G).mpr hG⟩ i := by
  rw [dehom, toChartFull_eq_mkChart i q G ((mem_homogeneousSubmodule q G).mpr hG)]
  apply HomogeneousLocalization.val_injective
  rfl

theorem toB_dehom {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
    (i : Fin (n + 1)) (G : MvPolynomial (Fin (n + 1)) A) :
    chartBaseChange A n (algebraMap A B) i (dehom A i G) =
      dehom B i (MvPolynomial.map (algebraMap A B) G) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, dehom_C, dehom_C]
    exact chartBaseChange_coeffToAway A n (algebraMap A B) i a
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, hf, MvPolynomial.map_X, dehom_X, awayMapX_ratio]

variable {Z : Scheme.{u}} (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))

/-- Evaluate a polynomial on the pullback of a standard chart. -/
noncomputable def chartHom (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →+* Γ(Z, ProjSpace.pullbackChart φ i) :=
  (evaluateChart φ i).comp (dehom k i).toRingHom

theorem chartHom_apply (i : Fin (n + 1)) (G : MvPolynomial (Fin (n + 1)) k) :
    chartHom φ i G = pullAway φ i (dehom k i G) := rfl

/-- Multiplication by the denominator variable raises every component to
a tested degree and does not change its evaluation on this chart. -/
theorem chartHom_eq_zero_of_mem (i : Fin (n + 1)) (m : ℕ) (J : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hJ : ∀ p ∈ J, ∀ e : ℕ, MvPolynomial.homogeneousComponent e p ∈ J)
    (hZ : ∀ (q : ℕ), m ≤ q → ∀ (p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k q)),
      (p : MvPolynomial (Fin (n + 1)) k) ∈ J → pullAway φ i (frac q p i) = 0)
    (G : MvPolynomial (Fin (n + 1)) k) (hG : G ∈ J) : chartHom φ i G = 0 := by
  classical
  have fixed : chartHom φ i (X i) = 1 := by
    change evaluateChart φ i (dehom k i (X i)) = _
    rw [dehom_X, ProjSpace.ratio_self, map_one]
  rw [← MvPolynomial.sum_homogeneousComponent G, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hom := (isHomogeneous_X_pow i m).mul (homogeneousComponent_isHomogeneous d G)
  have zero : chartHom φ i (X i ^ m * homogeneousComponent d G) = 0 := by
    rw [chartHom_apply, dehom_eq_frac i hom]
    exact hZ (m + d) (Nat.le_add_right _ _)
      ⟨_, (mem_homogeneousSubmodule _ _).mpr hom⟩ (J.mul_mem_left _ (hJ G hG d))
  rwa [map_mul, map_pow, fixed, one_pow, one_mul] at zero

end ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux
end AlgebraicCurves.Geometry.Projective.Proofs

namespace AlgebraicGeometry

open _root_.AlgebraicCurves.Geometry.Projective.Proofs
open ProjSpace_mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field.RM7Aux

section Coordinates

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {I : Type u} (b : Module.Basis I k K) {n : ℕ}

/-- Only finitely many field basis vectors occur in the coefficients of F. -/
private theorem expansion {d : ℕ} {F : MvPolynomial (Fin (n + 1)) K} (hom : F.IsHomogeneous d) :
    ∃ (s : Finset I) (P : I → MvPolynomial (Fin (n + 1)) k),
      (∀ j, (P j).IsHomogeneous d) ∧
      F = ∑ j ∈ s, C (b j) * MvPolynomial.map (algebraMap k K) (P j) := by
  classical
  let s := F.support.biUnion fun a => (b.repr (F.coeff a)).support
  let P := fun j : I => ∑ a ∈ F.support, monomial a (b.repr (F.coeff a) j)
  refine ⟨s, P, fun j => IsHomogeneous.sum _ _ _ ?_, ?_⟩
  · intro a ha
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hom (mem_support_iff.mp ha)
  · simp only [P, map_sum, Finset.mul_sum, MvPolynomial.map_monomial, C_mul_monomial]
    rw [Finset.sum_comm]
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← map_sum]
    apply congrArg (monomial a)
    have total := b.linearCombination_repr (F.coeff a)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at total
    have sub : (b.repr (F.coeff a)).support ⊆ s :=
      fun _ hj => Finset.mem_biUnion.mpr ⟨a, ha, hj⟩
    rw [Finset.sum_subset (f := fun j => b.repr (F.coeff a) j • b j) sub (fun j _ hj => by
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul])] at total
    exact total.symm.trans (Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm])

private theorem coefficients {A B : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (κ : K ≃ₗ[k] B) (s : Finset I) (a : I → A)
    (h : (∑ j ∈ s, a j ⊗ₜ[k] κ (b j)) = 0) (j : I) (hj : j ∈ s) : a j = 0 := by
  classical
  let coord := (b.coord j).comp κ.symm.toLinearMap
  let take := (TensorProduct.rid k A).toLinearMap.comp (coord.lTensor A)
  have eq := congrArg take h
  rw [map_sum, map_zero] at eq
  simpa only [take, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, coord, LinearEquiv.symm_apply_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_smul, zero_smul, one_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', ite_eq_left hj] using eq

end Coordinates

theorem ProjSpace.mem_map_iff_forall_app_awayToSection_eq_zero_of_baseChange_field
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι]
    (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π K n) (ι ≫ ProjSpace.π k n) (Spec.map (CommRingCat.ofHom
      (algebraMap k K))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map k K n) (m : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) k)) (hJ : ∀ p ∈ J, ∀ e : ℕ,
      MvPolynomial.homogeneousComponent e p ∈ J)
    (hZ : ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        (F ∈ J ↔ ∀ i : Fin (n + 1), ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin
          (n + 1)) k) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0)) :
    ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
        (F ∈ J.map (MvPolynomial.map (algebraMap k K)) ↔ ∀ i : Fin (n + 1), ((ι'.app
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) = 0) := by
  classical
  intro d hd F hom
  let p := ι' ≫ ProjSpace.π K n
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let U := ProjSpace.pullbackChart ι
  let V := ProjSpace.pullbackChart ι'
  have pre (i : Fin (n + 1)) : e ⁻¹ᵁ U i = V i := preimage_pullbackChart ι K ι' e hcomp i
  have base (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) k)
      {W : Z'.Opens} (h : W ≤ e ⁻¹ᵁ U i) (l : W ≤ V i) :
      (e.appLE (U i) W h).hom (chartHom ι i P) =
        rO l (chartHom ι' i (MvPolynomial.map (algebraMap k K) P)) := by
    rw [chartHom_apply, chartHom_apply, ← toB_dehom]
    exact restrictFun_app_pullAway ι K ι' e hcomp i (dehom k i P) h l
  have criterion (i : Fin (n + 1)) : chartHom ι' i F =
      pullAway ι' i (frac d ⟨F, (mem_homogeneousSubmodule d F).mpr hom⟩ i) := by
    rw [chartHom_apply, dehom_eq_frac i hom]
  change _ ↔ ∀ i, pullAway ι' i (frac d ⟨F, (mem_homogeneousSubmodule d F).mpr hom⟩ i) = 0
  constructor
  · intro member i
    rw [← criterion]
    have kill : J.map (MvPolynomial.map (algebraMap k K)) ≤ RingHom.ker (chartHom ι' i) := by
      rw [Ideal.map_le_iff_le_comap]
      intro P hp
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have vanish := chartHom_eq_zero_of_mem ι i m J hJ (fun q hq a ha =>
        (hZ q hq a.val ((mem_homogeneousSubmodule q _).mp a.property)).mp ha i) P hp
      have square := base i P (pre i).ge le_rfl
      rw [vanish, map_zero, rO_refl] at square
      exact square.symm
    exact RingHom.mem_ker.mp (kill member)
  intro vanishes
  let b := Module.Free.chooseBasis k K
  obtain ⟨s, P, degree, expand⟩ := expansion b hom
  rw [expand]
  refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
  apply (hZ d hd (P j) (degree j)).mpr
  intro i
  suffices chartHom ι i (P j) = 0 by
    rw [chartHom_apply, dehom_eq_frac i (degree j)] at this
    exact this
  let W := e ⁻¹ᵁ U i ⊓ p ⁻¹ᵁ ⊤
  have l : W ≤ V i := inf_le_left.trans (pre i).le
  let : Algebra k Γ(Z, U i) := Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ ProjSpace.π k n) (U i)
  let : Algebra k Γ(Spec (.of K), ⊤) := Scheme.TwoAffineOpenCover.algebraOfHom g ⊤
  let : Algebra k Γ(Z', W) := Scheme.TwoAffineOpenCover.algebraOfHom (e ≫ ι ≫ ProjSpace.π k n) W
  let κ : K ≃ₗ[k] Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.toAddEquiv.toLinearEquiv (by
      intro a x
      change (Scheme.ΓSpecIso (.of K)).inv.hom (a • x) = a • (Scheme.ΓSpecIso (.of K)).inv.hom x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      change _ = (Scheme.TwoAffineOpenCover.algebraOfHom g ⊤).algebraMap a
      rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.Hom.appLE_top_eq_appTop]
      exact congrArg (fun f => f.hom a)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))))
  obtain ⟨Φ, pure⟩ :=
    (Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback
      (ι ≫ ProjSpace.π k n) g e p hpb (U i) (ProjSpace.isAffineOpen_pullbackChart ι i)
      ⊤ (isAffineOpen_top _)).2
  refine coefficients b κ s (fun t => chartHom ι i (P t)) ?_ j hj
  apply Φ.injective
  have zero := congrArg (rO l) ((criterion i).trans (vanishes i))
  rw [expand, map_sum, map_sum, map_zero] at zero
  rw [map_sum, map_zero]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) zero
  rw [pure, base i (P t) inf_le_left l, map_mul, map_mul, mul_comm]
  congr 1
  rw [chartHom_apply, dehom_C, pullAway_algebraMap,
    Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom]
  rfl

end AlgebraicGeometry
