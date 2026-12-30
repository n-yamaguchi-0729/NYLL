/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBaseChangeIsosStructureSheaf
import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv

/-! # First cohomology after a quotient of the base

Right exactness acts directly on the Čech cokernel. A single comparison
with the quotient of H¹ gives both surjectivity and the congruence relation.
-/

public section
universe u
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem quotient_comparison {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (hA : Function.Surjective (algebraMap R A)) :
    ∃ e : (M ⧸ (RingHom.ker (algebraMap R A) • (⊤ : Submodule R M))) ≃ₗ[R] A ⊗[R] M,
      ∀ m, e (Submodule.Quotient.mk m) = 1 ⊗ₜ[R] m := by
  let I := RingHom.ker (algebraMap R A)
  let φ : (R ⧸ I) ≃ₐ[R] A :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R A) hA
  refine ⟨(TensorProduct.quotTensorEquivQuotSMul M I).symm.trans
    (TensorProduct.congr φ.toLinearEquiv (LinearEquiv.refl R M)), fun m => ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, map_one, LinearEquiv.refl_apply]

theorem H1baseChangeMap_surjective_and_eq_iff_of_surjective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A)) :
    Function.Surjective (𝒱.H1baseChangeMap c A) ∧
    ∀ x y : (𝒱.structureSheafSections c).H1,
      𝒱.H1baseChangeMap c A x = 𝒱.H1baseChangeMap c A y ↔
        x - y ∈ RingHom.ker (algebraMap R A) • (⊤ : Submodule R
          (𝒱.structureSheafSections c).H1) := by
    let M := (𝒱.structureSheafSections c).H1
    let I := RingHom.ker (algebraMap R A)
    obtain ⟨q, hq⟩ := quotient_comparison (M := M) hA
    obtain ⟨_, _, e, _, E, _, _, he, _, hE⟩ := 𝒱.exists_baseChangeIsos_structureSheaf c A
    let d := (𝒱.structureSheafSections c).cechDiff
    let F := E.symm.trans (d.cokernelBaseChangeEquiv A)
    have comparison (x : M) :
        F (𝒱.H1baseChangeMap c A x) = q (Submodule.Quotient.mk x) := by
      rw [hq]
      induction x using Submodule.Quotient.induction_on with
      | H m =>
        have lift : 𝒱.H1baseChangeMap c A (Submodule.Quotient.mk m) =
            E (Submodule.Quotient.mk ((1 : A) ⊗ₜ[R] m)) := by
          rw [hE, he, H1baseChangeMap_mk, baseChange_map01_apply]
        unfold F
        rw [lift, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rfl
    constructor
    · intro z
      obtain ⟨x, hx⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective (q.symm (F z))
      refine ⟨x, F.injective ((comparison x).trans ?_)⟩
      exact (congrArg q hx).trans (q.apply_symm_apply _)
    · intro x y
      rw [← F.injective.eq_iff, comparison, comparison, q.injective.eq_iff, Submodule.Quotient.eq]

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
