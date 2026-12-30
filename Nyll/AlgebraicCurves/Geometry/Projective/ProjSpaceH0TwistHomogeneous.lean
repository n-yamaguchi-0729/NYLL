/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjectiveTwistVanishingFieldDescent
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceRestrictFunAppAppAwayToSectionEqAppAwayToSectionMap
public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousSectionsH0
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq

/-! # Descent of polynomial generation in a fixed degree -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousSectionsH0

theorem liftForms
    {k K : Type u} [CommRing k] [CommRing K] [Algebra k K] {n d : ℕ}
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W]
    (f : ↥(homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k] V)
    (g : ↥(homogeneousSubmodule (Fin (n + 1)) K d) →ₗ[K] W)
    (e : K ⊗[k] V ≃ₗ[K] W)
    (nat : ∀ F : ↥(homogeneousSubmodule (Fin (n + 1)) k d),
      e (1 ⊗ₜ[k] f F) = g ⟨MvPolynomial.map (algebraMap k K) F.val,
        (mem_homogeneousSubmodule d _).mpr ((isHomogeneous_of_mem d F).map _)⟩)
    (G : MvPolynomial (Fin (n + 1)) K) (h : G.IsHomogeneous d) :
    ∃ x, e (f.baseChange K x) = g ⟨G, (mem_homogeneousSubmodule d G).mpr h⟩ := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    change e (f.baseChange K 0) = g 0
    rw [map_zero, map_zero, map_zero]
  | add P Q hp hq ih ik =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := ik
    refine ⟨x + y, ?_⟩
    rw [map_add, map_add, hx, hy, ← map_add] ; rfl
  | monomial a r ha =>
    have deg : a.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact ha
    let m : ↥(homogeneousSubmodule (Fin (n + 1)) k d) :=
      ⟨monomial a 1, (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial _ deg)⟩
    refine ⟨r • ((1 : K) ⊗ₜ[k] m), ?_⟩
    rw [map_smul, map_smul, LinearMap.baseChange_tmul, nat, ← map_smul]
    apply congrArg g
    apply Subtype.ext
    simp only [m, Submodule.coe_smul, map_monomial, map_one, smul_monomial,
      smul_eq_mul, mul_one]

private noncomputable def formCochain {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι] (d : ℕ) :
    ↥(homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
      (twist (ι ≫ ProjSpace.π k n) ι d).cochain (stdCoverPullback ι) 0 :=
  let p := ι ≫ ProjSpace.π k n
  let T := twist p ι d
  let S := stdCoverPullback ι
  (T.H0 S).subtype ∘ₗ Scheme.Modules.presheafAugmentation p T S ∘ₗ
    homogeneousEvaluation ι d ⊤

private theorem formCochain_val {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι] (d : ℕ)
    (F : ↥(homogeneousSubmodule (Fin (n + 1)) k d))
    (s : (stdCoverPullback ι).Idx 0) (i : Fin (n + 1)) :
    (formCochain ι d F s).val i = rO inf_le_right
      (chartVal ι d F (isHomogeneous_of_mem d F) i) :=
  rO_rO inf_le_right (inf_le_inf_right (pullbackChart ι i)
    (le_top : (stdCoverPullback ι).inter s ≤ ⊤)) _

theorem forall_H0_twist_exists_isHomogeneous_of_baseChange_field
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι]
    (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π K n) (ι ≫ ProjSpace.π k n) (Spec.map (CommRingCat.ofHom
      (algebraMap k K))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map k K n) (d : ℕ)
    (hK : ∀ c ∈ (ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).H0 (ProjSpace.stdCoverPullback ι'),
        ∃ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
          ∀ (s : (ProjSpace.stdCoverPullback ι').Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              rO
                  (inf_le_right : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart
                    ι' i ≤
                    ProjSpace.pullbackChart ι' i)
                  (ι'.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                    (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) :
    ∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).H0 (ProjSpace.stdCoverPullback ι),
        ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
          ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
            (c s).val i =
              rO
                  (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart
                    ι i ≤
                    ProjSpace.pullbackChart ι i)
                  (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                    (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ }))) := by
  obtain ⟨ε, comm, val⟩ :=
    exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι K ι' e hpb hcomp d
  let T := twist (ι ≫ ProjSpace.π k n) ι d
  let S := stdCoverPullback ι
  let T' := twist (ι' ≫ ProjSpace.π K n) ι' d
  let S' := stdCoverPullback ι'
  have zero : T.d S 0 ∘ₗ formCochain ι d = 0 :=
    LinearMap.ext fun F => LinearMap.mem_ker.mp
      ((Scheme.Modules.presheafAugmentation _ T S (homogeneousEvaluation ι d ⊤ F)).property)
  have ex : Function.Exact (formCochain ι d) (T.d S 0) := by
    apply reflectCochainExactness _ _ (T'.d S' 0) (ε 0) (ε 1) zero (comm 0)
    intro y hy
    obtain ⟨G, hG, chart⟩ := hK y (LinearMap.mem_ker.mpr hy)
    have rep : y = formCochain ι' d ⟨G, (mem_homogeneousSubmodule d _).mpr hG⟩ := by
      funext s
      apply twistObj.ext
      funext i
      rw [chart, formCochain_val]
      rfl
    rw [rep]
    refine liftForms (formCochain ι d) (formCochain ι' d) (ε 0) ?_ G hG
    intro F
    funext s
    apply twistObj.ext
    funext j
    have b : S'.inter s ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ pullbackChart ι j := by
      rw [ChartSectionsBaseChange.preimage_pullbackChart ι K ι' e hcomp j]
      exact inf_le_right
    have a : S'.inter s ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ (S.inter s ⊓ pullbackChart ι j) :=
      le_inf (inf_le_left.trans (ChartSectionsBaseChange.preimage_inter ι K ι' e hcomp s).ge) b
    erw [val 0 _ s j a, formCochain_val, formCochain_val]
    exact (ChartSectionsBaseChange.restrictFun_app_eq e _ a b _).trans
      (chartVal_baseChange ι K ι' e hcomp d F.val (isHomogeneous_of_mem d F) j b inf_le_right)
  intro c hc
  obtain ⟨F, rfl⟩ := (ex c).mp (LinearMap.mem_ker.mp hc)
  exact ⟨F.val, isHomogeneous_of_mem d F, formCochain_val ι d F⟩

end AlgebraicGeometry.ProjSpace
