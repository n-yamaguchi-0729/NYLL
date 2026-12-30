/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Scalar extension assembled from homogeneous pieces

The base change of the direct sum of homogeneous pieces is assembled degreewise.
-/

@[expose] public section

open TensorProduct DirectSum

universe u

namespace SchemeTheory.GradedBaseChange

variable {S : Type u} [CommRing S] (T : Type u) [CommRing T] [Algebra S T]
  (A : Type u) [CommRing A] [Algebra S A] (𝓐 : ℕ → Submodule S A) [GradedAlgebra 𝓐]
  (B : Type u) [CommRing B] [Algebra T B] [Algebra S B] [IsScalarTower S T B]
  (𝓑 : ℕ → Submodule T B) [GradedAlgebra 𝓑]
  (ϑ : A →ₐ[S] B) (hϑdeg : ∀ n, ∀ x ∈ 𝓐 n, ϑ x ∈ 𝓑 n)

/-- The degreewise linear map induced by the grading-preserving algebra homomorphism. -/
abbrev piece (n : ℕ) : 𝓐 n →ₗ[S] (𝓑 n).restrictScalars S :=
  ϑ.toLinearMap.restrict (p := 𝓐 n) (q := (𝓑 n).restrictScalars S) (hϑdeg n)

end SchemeTheory.GradedBaseChange

open SchemeTheory.GradedBaseChange in
/-- Degreewise base-change equivalences assemble to a bijective scalar-extension map
on the whole graded algebra. -/
theorem GradedAlgebra.bijective_tensorProduct_lift_of_forall_isBaseChange
    {S : Type u} [CommRing S] (T : Type u) [CommRing T] [Algebra S T]
    (A : Type u) [CommRing A] [Algebra S A] (𝓐 : ℕ → Submodule S A) [GradedAlgebra 𝓐]
    (B : Type u) [CommRing B] [Algebra T B] [Algebra S B] [IsScalarTower S T B]
    (𝓑 : ℕ → Submodule T B) [GradedAlgebra 𝓑]
    (ϑ : A →ₐ[S] B) (hϑdeg : ∀ n, ∀ x ∈ 𝓐 n, ϑ x ∈ 𝓑 n)
    (hbc : ∀ n, IsBaseChange T ((ϑ.toLinearMap.restrict (p := 𝓐 n)
      (q := (𝓑 n).restrictScalars S) (hϑdeg n))
      : 𝓐 n →ₗ[S] (𝓑 n).restrictScalars S)) :
    Function.Bijective
      (Algebra.TensorProduct.lift ϑ (IsScalarTower.toAlgHom S T B) (fun _ _ => Commute.all _ _) :
        A ⊗[S] T →ₐ[S] B) := by
  let source := (DirectSum.decomposeLinearEquiv 𝓐).symm
  let target : (⨁ n, ↥((𝓑 n).restrictScalars S)) ≃ₗ[T] B :=
    (DirectSum.decomposeLinearEquiv 𝓑).symm
  let branch (n : ℕ) := piece T A 𝓐 B 𝓑 ϑ hϑdeg n
  have hcomm : ϑ.toLinearMap.comp source.toLinearMap =
      (target.restrictScalars S).toLinearMap.comp (DirectSum.lmap branch) := by
    apply DirectSum.linearMap_ext
    intro n
    ext a
    simp only [LinearMap.comp_apply, source, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_symm_lof, DirectSum.lmap_lof]
    let image : ↥(𝓑 n) := ⟨ϑ a.val, hϑdeg n a.val a.property⟩
    exact (DirectSum.decomposeLinearEquiv_symm_lof 𝓑 n image).symm
  have baseChange : IsBaseChange T ϑ.toLinearMap :=
    (IsBaseChange.iff_of_equiv_comm source target hcomm).mp (IsBaseChange.directSum hbc)
  let e := (TensorProduct.comm S A T).trans (baseChange.equiv.restrictScalars S)
  let φ := Algebra.TensorProduct.lift ϑ (IsScalarTower.toAlgHom S T B) (fun _ _ => Commute.all _ _)
  have hφ : φ.toLinearMap = e.toLinearMap := by
    apply TensorProduct.ext'
    intro a t
    simp only [φ, e, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      Algebra.TensorProduct.lift_tmul, IsScalarTower.coe_toAlgHom', AlgHom.toLinearMap_apply]
    change ϑ a * algebraMap T B t = baseChange.equiv (t ⊗ₜ[S] a)
    rw [IsBaseChange.equiv_tmul, Algebra.smul_def, AlgHom.toLinearMap_apply]
    exact mul_comm _ _
  change Function.Bijective φ.toLinearMap
  rw [hφ]
  exact e.bijective
