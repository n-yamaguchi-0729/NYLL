/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ChartSectionsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearEquivTwistObj
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Tactic.Choose
import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.Basic

/-! # Scalar extension of the Čech complex of a projective twist

Use the first vertex of a simplex to trivialize the twist. On each other
chart the transition is a power of a frame unit, preserved by base change.
-/

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)
open CategoryTheory CategoryTheory.Limits MvPolynomial TensorProduct ChartSectionsBaseChange

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def component {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (p : X ⟶ Spec (.of A)) (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (d : ℕ) (U : X.Opens) (j : Fin (n + 1)) :
    (twist p f d).obj U →+ Γ(X, U ⊓ pullbackChart f j) where
  toFun x := x.val j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem extendTwist
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]
    (B : Type u) [CommRing B] [Algebra A B] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (pb : IsPullback e (ι' ≫ π B n) (ι ≫ π A n) (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (comm : e ≫ ι = ι' ≫ ProjSpace.map A B n) (d : ℕ)
    {U : Z.Opens} {V : Z'.Opens} (aff : IsAffineOpen U) (pre : e ⁻¹ᵁ U = V)
    {a : Fin (n + 1)} (ua : U ≤ pullbackChart ι a) (va : V ≤ pullbackChart ι' a) :
    ∃ E : B ⊗[A] (twist (ι ≫ π A n) ι d).obj U ≃ₗ[B] (twist (ι' ≫ π B n) ι' d).obj V,
      ∀ (x : (twist (ι ≫ π A n) ι d).obj U) j
          (h : V ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ (U ⊓ pullbackChart ι j)),
        (E (1 ⊗ₜ[A] x)).val j = rO h ((e.app (U ⊓ pullbackChart ι j)).hom (x.val j)) := by
  let p := ι ≫ π A n
  let q := ι' ≫ π B n
  let := Scheme.TwoAffineOpenCover.algebraOfHom p U
  let := Scheme.TwoAffineOpenCover.algebraOfHom q V
  have : IsScalarTower A Γ(Z, U) (twistObj p ι d U) := (twist p ι d).isScalarTower U
  have : IsScalarTower B Γ(Z', V) (twistObj q ι' d V) := (twist q ι' d).isScalarTower V
  obtain ⟨source, _, src⟩ := exists_linearEquiv_twistObj_of_le_pullbackChart p ι d ua
  obtain ⟨target, _, dst⟩ := exists_linearEquiv_twistObj_of_le_pullbackChart q ι' d va
  obtain ⟨ring, pure⟩ := e.chart_tensor_equiv p q pb U aff V pre
  refine ⟨((source.restrictScalars A).baseChange A B _ _).trans
    (ring.toLinearEquiv.trans (target.symm.restrictScalars B)), ?_⟩
  intro x j h
  change (target.symm (ring (((source.restrictScalars A).baseChange A B _ _)
    (1 ⊗ₜ[A] x)))).val j = _
  erw [LinearEquiv.baseChange_tmul, pure]
  have eval : x.val j = rO inf_le_right (frameUnit ι j a) ^ d *
      rO inf_le_left (source x) := by
    have H := src (source x) j
    erw [LinearEquiv.symm_apply_apply] at H
    exact H
  have chart : V ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ pullbackChart ι j := by
    rw [preimage_pullbackChart ι B ι' e comm]
    exact inf_le_right
  have under : V ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ U := inf_le_left.trans pre.ge
  rw [dst, eval, map_mul, map_pow, map_mul, map_pow,
    restrictFun_app_eq e _ h chart, restrictFun_app_eq e _ h under,
    restrictFun_app_frameUnit ι B ι' e comm j a chart inf_le_right]
  exact congrArg (rO inf_le_right (frameUnit ι' j a) ^ d * ·) (rO_rO pre.ge inf_le_left
    ((e.app U).hom (source x)))

theorem exists_linearEquiv_baseChange_cochain_twist_of_isPullback
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]
    (B : Type u) [CommRing B] [Algebra A B] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π B n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom
      (algebraMap A B))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (d : ℕ) :
    ∃ ε : ∀ i : ℕ,
        B ⊗[A] (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i
          ≃ₗ[B]
          (ProjSpace.twist (ι' ≫ ProjSpace.π B n) ι' d).cochain (ProjSpace.stdCoverPullback ι') i,
      (∀ i : ℕ,
        (ε (i + 1)).toLinearMap ∘ₗ ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).d
          (ProjSpace.stdCoverPullback ι) i).baseChange B =
          (ProjSpace.twist (ι' ≫ ProjSpace.π B n) ι' d).d (ProjSpace.stdCoverPullback ι') i ∘ₗ (ε
            i).toLinearMap) ∧
      (∀ (i : ℕ) (c : (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain
        (ProjSpace.stdCoverPullback ι) i)
        (s : (ProjSpace.stdCoverPullback ι).Idx i) (j : Fin (n + 1))
        (h : (ProjSpace.stdCoverPullback ι').inter s ⊓ ProjSpace.pullbackChart ι' j ≤
          e ⁻¹ᵁ ((ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι j)),
        (ε i ((1 : B) ⊗ₜ[A] c) s).val j =
          rO h ((e.app ((ProjSpace.stdCoverPullback ι).inter s ⊓
            ProjSpace.pullbackChart ι j)) ((c s).val j))) := by
  classical
  let K := stdCoverPullback ι
  let K' := stdCoverPullback ι'
  let F := twist (ι ≫ π A n) ι d
  let G := twist (ι' ≫ π B n) ι' d
  choose E pure using fun (i : ℕ) (s : K.Idx i) =>
    extendTwist ι B ι' e hpb hcomp d (U := K.inter s) (by
      change {t : Fin (i + 1) → ULift.{u} (Fin (n + 1)) // StrictMono t} at s
      have aff := (Stacks.ProjectiveCohomology.isAffineOpen_iInf_basicOpen_X A
        (fun j => (s.val j).down)).preimage ι
      rw [Stacks.ProjectiveCohomology.preimage_iInf] at aff
      exact aff)
      (preimage_inter ι B ι' e hcomp s) (a := (s.val 0).down)
      (K.inter_le s 0) (K'.inter_le s 0)
  let instG (i : ℕ) (s : K.Idx i) : AddCommGroup (G.obj (K'.inter s)) :=
    G.addCommGroup _
  let instM (i : ℕ) (s : K.Idx i) : Module B (G.obj (K'.inter s)) := G.module _
  let ε (i : ℕ) : B ⊗[A] F.cochain K i ≃ₗ[B] G.cochain K' i :=
    (TensorProduct.piRight A B B (fun s : K.Idx i => F.obj (K.inter s))).trans
      (LinearEquiv.piCongrRight (fun s : K.Idx i => E i s))
  have natural (i : ℕ) (c : F.cochain K i) (s : K.Idx i) (j : Fin (n + 1))
      (h : K'.inter s ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ (K.inter s ⊓ pullbackChart ι j)) :
      (ε i (1 ⊗ₜ[A] c) s).val j =
        rO h ((e.app (K.inter s ⊓ pullbackChart ι j)).hom ((c s).val j)) := by
    have coord := congrFun (TensorProduct.piRightHom_tmul A B B
      (fun t : K.Idx i => F.obj (K.inter t)) 1 c) s
    exact (congrArg (fun x => (E i s x).val j) coord).trans (pure i s (c s) j h)
  refine ⟨ε, fun i => ?_, natural⟩
  have pre {q : ℕ} (s : K.Idx q) (j : Fin (n + 1)) :
      K'.inter s ⊓ pullbackChart ι' j ≤ e ⁻¹ᵁ (K.inter s ⊓ pullbackChart ι j) :=
    le_inf (inf_le_left.trans (preimage_inter ι B ι' e hcomp s).ge)
      (inf_le_right.trans (preimage_pullbackChart ι B ι' e hcomp j).ge)
  have square (c : F.cochain K i) :
      ε (i + 1) (1 ⊗ₜ[A] F.d K i c) = G.d K' i (ε i (1 ⊗ₜ[A] c)) := by
    funext s
    apply twistObj.ext
    funext j
    rw [natural _ _ _ _ (pre s j)]
    change rO (pre s j) ((e.app _).hom
      (component (ι ≫ π A n) ι d _ j (F.d K i c s))) =
      component (ι' ≫ π B n) ι' d _ j (G.d K' i (ε i (1 ⊗ₜ[A] c)) s)
    erw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
    erw [map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    erw [map_zsmul, map_zsmul, map_zsmul]
    refine congrArg (((-1 : ℤ) ^ (t : ℕ)) • ·) ?_
    let r := inf_le_inf_right (pullbackChart ι j) (CechCochains.inter_le_omit K.U s.val t)
    let r' := inf_le_inf_right (pullbackChart ι' j) (CechCochains.inter_le_omit K'.U s.val t)
    change rO (pre s j) ((e.app _).hom (rO r ((c (K.face s t)).val j))) =
      rO r' ((ε i (1 ⊗ₜ[A] c) (K.face s t)).val j)
    erw [natural i c _ _ (pre (K.face s t) j), rO_rO]
    exact restrictFun_app_eq e r _ _ _
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn
  case add x y hx hy => rw [map_add, map_add, hx, hy]
  case tmul b c =>
    have factor : b ⊗ₜ[A] c = b • ((1 : B) ⊗ₜ[A] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [factor, map_smul, map_smul]
    exact congrArg (b • ·) (by
      rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.comp_apply]
      exact square c)

end AlgebraicGeometry.ProjSpace
