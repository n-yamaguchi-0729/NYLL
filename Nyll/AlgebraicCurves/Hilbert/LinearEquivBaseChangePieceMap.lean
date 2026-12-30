/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Conv
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Scalar extension of a homogeneous quotient

The extended polynomial algebra is a tensor product. Its degree projection
presents both candidate modules as quotients of the same polynomial space.
Comparing the kernels does not require flatness of the coefficient extension.
-/

@[expose] public section

open MvPolynomial
open scoped TensorProduct

namespace AlgebraicCurves.Hilbert.Proofs
namespace S_AlgebraicGeometry_HilbertFunctor_exists_linearEquiv_baseChange_piece_map.HilbPieceBC

theorem homogeneousComponent_map {A : Type*} {B : Type*} {σ : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (d : ℕ) (p : MvPolynomial σ A) :
    homogeneousComponent d (MvPolynomial.map φ p) =
      MvPolynomial.map φ (homogeneousComponent d p) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split
  · rfl
  · exact (map_zero φ).symm

end S_AlgebraicGeometry_HilbertFunctor_exists_linearEquiv_baseChange_piece_map.HilbPieceBC
end AlgebraicCurves.Hilbert.Proofs

namespace AlgebraicGeometry.HilbertFunctor

open AlgebraicCurves.Hilbert.Proofs
open S_AlgebraicGeometry_HilbertFunctor_exists_linearEquiv_baseChange_piece_map.HilbPieceBC

variable {σ : Type*} {A : Type*} [CommRing A] (I : Ideal (MvPolynomial σ A)) (d : ℕ)

/-- Project to a homogeneous quotient, allowing arbitrary polynomial representatives. -/
private noncomputable def projectForm : MvPolynomial σ A →ₗ[A] piece I d :=
  (relations I d).mkQ ∘ₗ (homogeneousComponent d).codRestrict
    (homogeneousSubmodule σ A d) (homogeneousComponent_mem d)

private theorem project_form (p : ↥(homogeneousSubmodule σ A d)) :
    projectForm I d p.val = Submodule.Quotient.mk p := by
  change (relations I d).mkQ ⟨_, homogeneousComponent_mem d p.val⟩ = (relations I d).mkQ p
  refine congrArg (relations I d).mkQ (Subtype.ext ?_)
  change homogeneousComponent d p.val = p.val
  rw [homogeneousComponent_of_mem p.property, ite_eq_left rfl]

private theorem project_surjective : Function.Surjective (projectForm I d) := by
  intro y
  obtain ⟨p, rfl⟩ := (relations I d).mkQ_surjective y
  exact ⟨p.val, project_form I d p⟩

private theorem project_zero (p : MvPolynomial σ A) :
    projectForm I d p = 0 ↔ homogeneousComponent d p ∈ I :=
  Submodule.Quotient.mk_eq_zero (relations I d)

variable {B : Type*} [CommRing B] [Algebra A B]

local notation "φ" => (MvPolynomial.map (algebraMap A B) : MvPolynomial σ A →+* MvPolynomial σ B)

/-- Test a linear assertion after scalar extension on the original polynomials. -/
private theorem extend_test (P : MvPolynomial σ B → Prop)
    (sum : ∀ x y, P x → P y → P (x + y))
    (test : ∀ b : B, ∀ p : MvPolynomial σ A, P (b • φ p)) (q : MvPolynomial σ B) : P q := by
  obtain ⟨z, rfl⟩ := (algebraTensorAlgEquiv (σ := σ) A B).surjective q
  induction z using TensorProduct.inductionOn with
  | tmul b p => rw [algebraTensorAlgEquiv_tmul]; exact test b p
  | add x y hx hy => rw [map_add]; exact sum _ _ hx hy

/-- An extended ideal is spanned over the coefficient ring by the old ideal. -/
private theorem extended_le (V : Submodule B (MvPolynomial σ B)) (h : ∀ p ∈ I, φ p ∈ V)
    {q : MvPolynomial σ B} (hq : q ∈ I.map φ) : q ∈ V := by
  obtain ⟨m, a, g, eq⟩ := Submodule.mem_span_set'.mp
    (show q ∈ Ideal.span (φ '' (I : Set (MvPolynomial σ A))) from hq)
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨p, hp, e⟩ := (g i).property
  rw [smul_eq_mul, ← e]
  refine extend_test (A := A) (fun x => x * φ p ∈ V)
    (fun x y hx hy => by rw [add_mul]; exact V.add_mem hx hy) ?_ _
  intro b r
  rw [smul_mul_assoc, ← map_mul]
  exact V.smul_mem b (h _ (I.mul_mem_left _ hp))

private theorem compare_presentations (graded : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) :
    ∃ e : B ⊗[A] piece I d ≃ₗ[B] piece (I.map φ) d,
      ∀ p : MvPolynomial σ A, e (1 ⊗ₜ[A] projectForm I d p) = projectForm (I.map φ) d (φ p) := by
  let π := projectForm I d
  let τ := projectForm (I.map φ) d
  let E := algebraTensorAlgEquiv (σ := σ) A B
  let ρ := (π.baseChange B) ∘ₗ E.symm.toLinearMap
  have calcρ (p : MvPolynomial σ A) : ρ (φ p) = 1 ⊗ₜ[A] π p := by
    have h : E ((1 : B) ⊗ₜ[A] p) = φ p := by
      rw [algebraTensorAlgEquiv_tmul, one_smul]
    change π.baseChange B (E.symm (φ p)) = _
    rw [← h, AlgEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have keep (q : MvPolynomial σ B) : ρ (homogeneousComponent d q) = ρ q := by
    refine extend_test (A := A) (fun x => ρ (homogeneousComponent d x) = ρ x)
      (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]) ?_ q
    intro b p
    rw [map_smul, map_smul, map_smul, homogeneousComponent_map, calcρ, calcρ]
    exact congrArg (fun x => b • ((1 : B) ⊗ₜ[A] x))
      (project_form I d ⟨_, homogeneousComponent_mem d p⟩)
  have le : LinearMap.ker τ ≤ LinearMap.ker ρ := by
    intro q hq
    rw [LinearMap.mem_ker, ← keep]
    refine extended_le I (LinearMap.ker ρ) ?_ ((project_zero _ d q).mp hq)
    intro p hp
    rw [LinearMap.mem_ker, calcρ, show π p = 0 from (project_zero I d p).mpr (graded p hp d),
      TensorProduct.tmul_zero]
  let coeff : MvPolynomial σ A →ₐ[A] MvPolynomial σ B := mapAlgHom (Algebra.ofId A B)
  let v := (τ.restrictScalars A) ∘ₗ coeff.toLinearMap
  have kill : LinearMap.ker π ≤ LinearMap.ker v := by
    intro p hp
    change projectForm (I.map φ) d (φ p) = 0
    rw [project_zero, homogeneousComponent_map]
    exact Ideal.mem_map_of_mem _ ((project_zero I d p).mp hp)
  let u := (LinearMap.ker π).liftQ v kill ∘ₗ
    (π.quotKerEquivOfSurjective (project_surjective I d)).symm.toLinearMap
  have comm (p : MvPolynomial σ A) : u (π p) = τ (φ p) := by
    exact congrArg ((LinearMap.ker π).liftQ v kill)
      (LinearMap.quotKerEquivOfSurjective_symm_apply (f := π) (project_surjective I d) p)
  have factor (q : MvPolynomial σ B) : u.liftBaseChange B (ρ q) = τ q := by
    refine extend_test (A := A) (fun x => u.liftBaseChange B (ρ x) = τ x)
      (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy]) ?_ q
    intro b p
    rw [map_smul, map_smul, map_smul, calcρ, LinearMap.liftBaseChange_tmul, one_smul, comm]
  have onto : Function.Surjective ρ :=
    (LinearMap.baseChange_surjective B (project_surjective I d)).comp E.symm.surjective
  have bij : Function.Bijective (u.liftBaseChange B) := by
    refine ⟨?_, fun x => ?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨q, rfl⟩ := onto x
      exact le (show q ∈ LinearMap.ker τ from (factor q).symm.trans hx)
    · obtain ⟨q, rfl⟩ := project_surjective (I.map φ) d x
      exact ⟨ρ q, factor q⟩
  refine ⟨LinearEquiv.ofBijective _ bij, fun p => ?_⟩
  have h := factor (φ p)
  rw [calcρ] at h
  exact h

theorem exists_linearEquiv_baseChange_piece_map
    (n : ℕ) (A : Type*) (B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) :
    (∀ q ∈ I.map (MvPolynomial.map (algebraMap A B)), ∀ d : ℕ,
        homogeneousComponent d q ∈ I.map (MvPolynomial.map (algebraMap A B))) ∧
    ∀ d : ℕ, ∃ e : B ⊗[A] piece I d ≃ₗ[B] piece (I.map (MvPolynomial.map (algebraMap A B))) d,
      ∀ (p : MvPolynomial (Fin (n + 1)) A) (hp : p.IsHomogeneous d),
        e (1 ⊗ₜ[A] Submodule.Quotient.mk ⟨p, hp⟩) =
          Submodule.Quotient.mk ⟨MvPolynomial.map (algebraMap A B) p, hp.map (algebraMap A B)⟩ := by
  constructor
  · intro q hq d
    let J := I.map (MvPolynomial.map (algebraMap A B))
    refine (project_zero J d q).mp (extended_le I (LinearMap.ker (projectForm J d)) ?_ hq)
    intro p hp
    rw [LinearMap.mem_ker, project_zero, homogeneousComponent_map]
    exact Ideal.mem_map_of_mem _ (hI p hp d)
  · intro d
    obtain ⟨e, formula⟩ := compare_presentations (B := B) I d hI
    refine ⟨e, fun p hp => ?_⟩
    rw [← project_form I d ⟨p, hp⟩, formula]
    exact project_form _ d ⟨_, hp.map (algebraMap A B)⟩

end AlgebraicGeometry.HilbertFunctor
