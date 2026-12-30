/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.ProjSpaceLinearEquivBaseChangeCochainTwist

/-! # Reflection of exactness on twisted Čech complexes -/

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- It suffices to lift cycles in the comparison complex to tensors in the
preceding degree. This also works at the augmentation. -/
theorem reflectCochainExactness
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A B C D E : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (δ : D →ₗ[K] E)
    (u₀ : K ⊗[k] B ≃ₗ[K] D) (u₁ : K ⊗[k] C ≃ₗ[K] E)
    (zero : g ∘ₗ f = 0)
    (comm : u₁.toLinearMap ∘ₗ g.baseChange K = δ ∘ₗ u₀.toLinearMap)
    (lift : ∀ y : D, δ y = 0 → ∃ x, u₀ (f.baseChange K x) = y) :
    Function.Exact f g := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact k K f g
  change Function.Exact (f.baseChange K) (g.baseChange K)
  apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range
  · rw [← LinearMap.baseChange_comp, zero, LinearMap.baseChange_zero]
  intro z hz
  have e : u₁ (g.baseChange K z) = δ (u₀ z) := LinearMap.congr_fun comm z
  obtain ⟨x, hx⟩ := lift (u₀ z) (e.symm.trans (by rw [LinearMap.mem_ker.mp hz, map_zero]))
  exact ⟨x, u₀.injective hx⟩

theorem subsingleton_HSucc_twist_of_subsingleton_HSucc_twist_baseChange_field
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom ι]
    (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}}
    (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsAffineHom ι']
    (e : Z' ⟶ Z)
    (hpb : IsPullback e (ι' ≫ ProjSpace.π K n) (ι ≫ ProjSpace.π k n) (Spec.map (CommRingCat.ofHom
      (algebraMap k K))))
    (hcomp : e ≫ ι = ι' ≫ ProjSpace.map k K n) (d i : ℕ)
    (hK : Subsingleton ((ProjSpace.twist (ι' ≫ ProjSpace.π K n) ι' d).HSucc
      (ProjSpace.stdCoverPullback ι') i)) :
    Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback ι)
      i) := by
  obtain ⟨ε, comm, _⟩ :=
    exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι K ι' e hpb hcomp d
  let T := twist (ι ≫ ProjSpace.π k n) ι d
  let S := stdCoverPullback ι
  let T' := twist (ι' ≫ ProjSpace.π K n) ι' d
  let S' := stdCoverPullback ι'
  rw [Submodule.Quotient.subsingleton_iff] at hK ⊢
  have ex : Function.Exact (T.d S i) (T.d S (i + 1)) := by
    apply reflectCochainExactness _ _ (T'.d S' (i + 1)) (ε (i + 1)) (ε (i + 2))
      (T.d_comp_d S i) (comm (i + 1))
    intro y hy
    have mem : (⟨y, LinearMap.mem_ker.mpr hy⟩ : LinearMap.ker (T'.d S' (i + 1))) ∈
        (LinearMap.range (T'.d S' i)).comap (LinearMap.ker (T'.d S' (i + 1))).subtype :=
      hK.ge Submodule.mem_top
    obtain ⟨w, hw⟩ := Submodule.mem_comap.mp mem
    obtain ⟨x, rfl⟩ := (ε i).surjective w
    exact ⟨x, (LinearMap.congr_fun (comm i) x).trans hw⟩
  apply eq_top_iff.mpr
  intro z _
  exact Submodule.mem_comap.mpr ((ex z.val).mp (LinearMap.mem_ker.mp z.property))

end AlgebraicGeometry.ProjSpace
