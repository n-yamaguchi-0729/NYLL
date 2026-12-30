/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SplitIfs
public import StacksCore.RingTheory.Nakayama

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Lifting a pointed basis from a monogenic fibre

Nakayama gives surjectivity of polynomial evaluation. The characteristic
polynomial supplies a relation of the required degree, and lifting this
relation gives a free source of the required rank. Arbitrary lifts of a
basis then form a basis, so the vector over the unit can be chosen first.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_exists_lift_basis_of_surjective_of_monogenic_specialFibre

open Polynomial

universe u v w x

noncomputable section

namespace MonogenicLiftSol

private theorem evaluation_onto {R C : Type*} [CommRing R] [IsLocalRing R] [CommRing C]
    [Algebra R C] [Module.Finite R C] (y : C)
    (h : ∀ x : C, ∃ f : R[X], x - aeval y f ∈
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R C)) :
    Function.Surjective (aeval y : R[X] →ₐ[R] C) := by
  refine LinearMap.surjective_of_surjective_comp_mkQ (aeval y : R[X] →ₐ[R] C).toLinearMap
    (IsLocalRing.maximalIdeal R) (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
  intro x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨f, hf⟩ := h z
  exact ⟨f, ((Submodule.Quotient.eq _).mpr hf).symm⟩

-- The images of the source basis give a left inverse to the reduced lift matrix.
private theorem lifts_form_basis {S R D C ι : Type*} [CommRing S] [CommRing R]
    [CommRing D] [CommRing C] [Algebra S D] [Algebra R C] [Finite ι]
    (π : S →+* R) [IsLocalHom π] (σ : D →+* C)
    (scalars : ∀ s, σ (algebraMap S D s) = algebraMap R C (π s))
    (b : Module.Basis ι S D) (e : Module.Basis ι R C) (v : ι → D)
    (hv : ∀ i, σ (v i) = e i) : ∃ b' : Module.Basis ι S D, ∀ i, b' i = v i := by
  classical
  let := Fintype.ofFinite ι
  have scale (r : S) (x : D) : σ (r • x) = π r • σ x := by
    simp only [Algebra.smul_def, map_mul, scalars]
  have inverse : e.toMatrix (σ ∘ b) * π.mapMatrix (b.toMatrix v) = 1 := by
    rw [← e.toMatrix_self]
    ext i j
    have sum := (congrArg σ (b.sum_repr (v j))).trans (hv j)
    rw [map_sum] at sum
    have coordinate := congrArg (fun x => e.repr x i) sum
    simp only [scale, map_sum, sum_apply, map_smul, smul_apply,
      smul_eq_mul] at coordinate
    rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) coordinate
    exact mul_comm _ _
  have det := congrArg Matrix.det inverse
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det] at det
  have prod : IsUnit ((e.toMatrix (σ ∘ b)).det * π (b.toMatrix v).det) := by
    rw [det]
    exact isUnit_one
  have unit : IsUnit (b.toMatrix v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_map_iff π _).mp (isUnit_of_mul_isUnit_right prod))
  rw [b.toMatrix_eq_toMatrix_constr] at unit
  have auto := (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_toMatrix_iff b).mp unit)
  exact ⟨b.map (LinearEquiv.ofBijective _ auto), fun i => b.constr_basis ℕ v i⟩

open Classical in
theorem main
    (R' : Type u) [CommRing R'] [IsLocalRing R'] (R : Type v) [CommRing R] [IsLocalRing R]
    (π : R' →+* R) (hπ : Function.Surjective π)
    (C : Type w) [CommRing C] [Algebra R C] (ι : Type x) [Finite ι]
    (e : Module.Basis ι R C) (i₀ : ι) (he : e i₀ = 1)
    (y : C) (hy : ∀ z : C, ∃ q : R[X],
      z - aeval y q ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R C)) :
    ∃ (C' : Type u) (_ : CommRing C') (_ : Algebra R' C') (e' : Module.Basis ι R' C')
      (σ : C' →+* C),
      e' i₀ = 1 ∧ (∀ r, σ (algebraMap R' C' r) = algebraMap R C (π r)) ∧ ∀ i, σ (e' i) = e i := by
  let : Fintype ι := Fintype.ofFinite ι
  have : Module.Finite R C := Module.Finite.of_basis e
  have : Module.Free R C := Module.Free.of_basis e
  have : IsLocalHom π := hπ.isLocalHom
  let μ := Algebra.lmul R C y
  obtain ⟨F, red, degree, monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hπ μ.charpoly) (LinearMap.charpoly_monic μ)
  have cardinal : F.natDegree = Fintype.card ι :=
    degree.trans ((LinearMap.charpoly_natDegree μ).trans (Module.finrank_eq_card_basis e))
  let b := (AdjoinRoot.powerBasis' monic).basis.reindex
    (Fintype.equivFinOfCardEq cardinal.symm).symm
  have root : F.eval₂ ((algebraMap R C).comp π) y = 0 := by
    rw [← eval₂_map, red]
    exact Algebra.aeval_self_charpoly_lmul (R := R) y
  let σ := AdjoinRoot.lift ((algebraMap R C).comp π) y root
  have scalars (r) : σ (algebraMap R' (AdjoinRoot F) r) = algebraMap R C (π r) := by
    rw [AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.lift_of root
  have onto (x : C) : ∃ z : AdjoinRoot F, σ z = x := by
    obtain ⟨q, hq⟩ := evaluation_onto y hy x
    obtain ⟨q', hq'⟩ := Polynomial.map_surjective π hπ q
    refine ⟨AdjoinRoot.mk F q', (AdjoinRoot.lift_mk root q').trans ?_⟩
    rw [← eval₂_map, hq']
    exact hq
  choose w hw using onto
  let v := Function.update (w ∘ e) i₀ 1
  have image (i) : σ (v i) = e i := by
    by_cases ne : i = i₀
    · rw [ne, show v i₀ = 1 from Function.update_self _ _ _, map_one, he]
    · rw [show v i = w (e i) from Function.update_of_ne ne _ _, hw]
  obtain ⟨b', hb'⟩ := lifts_form_basis π σ scalars b e v image
  exact ⟨AdjoinRoot F, inferInstance, inferInstance, b', σ,
    (hb' i₀).trans (Function.update_self _ _ _), scalars,
    fun i => (congrArg σ (hb' i)).trans (image i)⟩

end MonogenicLiftSol

end

theorem _root_.Algebra.exists_lift_basis_of_surjective_of_monogenic_specialFibre
    (R' : Type u) [CommRing R'] [IsLocalRing R'] (R : Type v) [CommRing R] [IsLocalRing R]
    (π : R' →+* R) (hπ : Function.Surjective π)
    (C : Type w) [CommRing C] [Algebra R C] (ι : Type x) [Finite ι]
    (e : Module.Basis ι R C) (i₀ : ι) (he : e i₀ = 1)
    (hmono : ∃ y : C, ∀ z : C, ∃ q : R[X],
      z - aeval y q ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R C)) :
    ∃ (C' : Type u) (_ : CommRing C') (_ : Algebra R' C') (e' : Module.Basis ι R' C')
      (σ : C' →+* C),
      e' i₀ = 1 ∧ (∀ r, σ (algebraMap R' C' r) = algebraMap R C (π r)) ∧ ∀ i, σ (e' i) = e i := by
  exact hmono.elim fun y hy => MonogenicLiftSol.main R' R π hπ C ι e i₀ he y hy

end Algebra_exists_lift_basis_of_surjective_of_monogenic_specialFibre
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
