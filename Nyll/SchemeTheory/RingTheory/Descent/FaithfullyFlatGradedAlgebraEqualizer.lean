/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.SplitIfs
public import Nyll.SchemeTheory.RingTheory.Descent.FaithfullyFlatAlgebraEqualizer
import Mathlib.RingTheory.GradedAlgebra.TensorProduct

/-!
# Homogeneous invariants of faithfully flat algebra descent

The degree-preserving hypothesis makes every homogeneous component of an invariant
upstairs element invariant, because the two maps of graded algebras commute with the
homogeneous projections. The ungraded faithfully flat descent theorem supplies bijectivity.
-/

@[expose] public section

universe u

open TensorProduct Algebra.TensorProduct

private theorem gradedAlgHom_commutes_proj {R C D : Type u} [CommRing R]
    [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]
    {CGrade : ℕ → Submodule R C} {DGrade : ℕ → Submodule R D}
    [GradedAlgebra CGrade] [GradedAlgebra DGrade]
    (f : CGrade →ₐᵍ[R] DGrade) (n : ℕ) (x : C) :
    GradedAlgebra.proj DGrade n (f x) = f (GradedAlgebra.proj CGrade n x) := by
  let fₗ := f.toAlgHom.toLinearMap
  have h : (GradedAlgebra.proj DGrade n).comp fₗ = fₗ.comp (GradedAlgebra.proj CGrade n) := by
    apply DirectSum.decompose_lhom_ext CGrade
    intro i
    apply LinearMap.ext
    intro y
    change GradedAlgebra.proj DGrade n (f y.val) = f (GradedAlgebra.proj CGrade n y.val)
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
    have hfy : f y.val ∈ DGrade i := f.map_mem y.property
    by_cases hi : i = n
    · subst i
      rw [DirectSum.decompose_of_mem_same DGrade hfy,
        DirectSum.decompose_of_mem_same CGrade y.property]
    · rw [DirectSum.decompose_of_mem_ne DGrade hfy hi,
        DirectSum.decompose_of_mem_ne CGrade y.property hi, map_zero]
  exact LinearMap.congr_fun h x

theorem Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_cocycle
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    [Module.FaithfullyFlat S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A') [GradedAlgebra 𝒜']
    (φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A')
    (hφlin : φ.toAlgHom.comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
      Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A'))
    (hφdeg : ∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S',
      φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S')
    (hφcoc : (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S')
        (Algebra.TensorProduct.comm S A' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S A' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S A')
                (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S A' S' S').toAlgHom)))))
    :
    let A : Subalgebra S A' :=
      AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A')
    Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val
      (fun s a => Commute.all (algebraMap S' A' s) (A.val a))) ∧
      (∀ a ∈ A, ∀ n : ℕ, (DirectSum.decompose 𝒜' a n : A') ∈ A) := by
  intro A
  refine ⟨Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_descentDatum
    S' A' φ hφlin hφcoc, ?_⟩
  let CGrade (n : ℕ) := (𝒜' n).restrictScalars S
  let DGrade (n : ℕ) := ((CGrade n).baseChange S').restrictScalars S
  let coaction : CGrade →ₐᵍ[S] DGrade :=
    ⟨φ.toAlgHom.comp Algebra.TensorProduct.includeLeft, fun {n x} hx => hφdeg n x hx 1⟩
  let inclusion : CGrade →ₐᵍ[S] DGrade := GradedAlgHom.includeRight S' CGrade
  intro a ha n
  have fixed : coaction a = inclusion a := (AlgHom.mem_equalizer _ _ a).mp ha
  have projected := congrArg (GradedAlgebra.proj DGrade n) fixed
  rw [gradedAlgHom_commutes_proj coaction n, gradedAlgHom_commutes_proj inclusion n] at projected
  exact (AlgHom.mem_equalizer _ _ _).mpr projected
