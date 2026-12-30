/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay

/-! # The kernel of restriction to a hyperplane -/

@[expose] public section

namespace MvPolynomial

open AlgebraicGeometry.HilbertFunctor

universe u

section

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin (n + 1)) K
local notation "V" => homogeneousSubmodule (Fin (n + 1)) K

/-- Multiplication into the next graded quotient, before taking the source quotient. -/
noncomputable def timesLinear (J : Ideal P) (ℓ : P) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    ↥(V d) →ₗ[K] piece J (d + 1) :=
  (Submodule.comap (V (d + 1)).subtype (J.restrictScalars K)).mkQ ∘ₗ
    LinearMap.codRestrict (V (d + 1)) ((LinearMap.mulRight K ℓ) ∘ₗ (V d).subtype)
      (fun x => (show IsHomogeneous x.val d from x.property).mul hℓ)

theorem timesLinear_ker (J : Ideal P) (ℓ : P) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    LinearMap.ker (timesLinear J ℓ hℓ d) =
      Submodule.comap (V d).subtype ((Submodule.colon J {ℓ}).restrictScalars K) := by
  ext x
  rw [LinearMap.mem_ker, timesLinear, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change x.val * ℓ ∈ J ↔ x.val ∈ Submodule.colon J {ℓ}
  exact Submodule.mem_colon_singleton.symm

theorem finrank_section_range (J : Ideal P)
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : P) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) +
      Module.finrank K ↥(LinearMap.range (timesLinear J ℓ hℓ d)) =
        Module.finrank K (piece J (d + 1)) := by
  let A := Submodule.comap (V (d + 1)).subtype (J.restrictScalars K)
  let B := Submodule.comap (V (d + 1)).subtype ((J ⊔ Ideal.span {ℓ}).restrictScalars K)
  have le : A ≤ B := by
    intro x hx
    change (x : MvPolynomial _ K) ∈ J ⊔ Ideal.span {ℓ}
    exact Ideal.mem_sup_left (show (x : MvPolynomial _ K) ∈ J from hx)
  let times : ↥(V d) →ₗ[K] ↥(V (d + 1)) :=
    LinearMap.codRestrict (V (d + 1)) ((LinearMap.mulRight K ℓ) ∘ₗ (V d).subtype)
      (fun x => (show IsHomogeneous x.val d from x.property).mul hℓ)
  let f := A.mkQ ∘ₗ times
  have image : LinearMap.ker (Submodule.factor le) = LinearMap.range f := by
    apply le_antisymm
    · intro u hu
      obtain ⟨x, rfl⟩ := A.mkQ_surjective u
      rw [LinearMap.mem_ker, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hu
      change (x : MvPolynomial _ K) ∈ J ⊔ Ideal.span {ℓ} at hu
      obtain ⟨j, hj, y, hy, eq⟩ := Submodule.mem_sup.mp hu
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      let p : ↥(V d) := ⟨homogeneousComponent d g, homogeneousComponent_mem _ _⟩
      let q : ↥(V (d + 1)) := ⟨homogeneousComponent (d + 1) j, homogeneousComponent_mem _ _⟩
      have sum : q + times p = x := by
        apply Subtype.ext
        change homogeneousComponent (d + 1) j + homogeneousComponent d g * ℓ = x.val
        have shift := homogeneousComponent_mul_of_isHomogeneous_right hℓ g d
        rw [Nat.add_comm 1 d] at shift
        rw [← shift, ← map_add, eq, homogeneousComponent_of_mem x.property, ite_eq_left rfl]
      have zero : A.mkQ q = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hJ j hj (d + 1))
      refine ⟨p, ?_⟩
      change A.mkQ (times p) = A.mkQ x
      rw [← sum, map_add, zero, zero_add]
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, show f x = A.mkQ (times x) from rfl,
        Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change (x : MvPolynomial _ K) * ℓ ∈ J ⊔ Ideal.span {ℓ}
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩)
  have rank := LinearMap.finrank_range_add_finrank_ker (Submodule.factor le)
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective le), finrank_top, image] at rank
  exact rank

theorem finrank_piece_colon (J : Ideal P)
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : P) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    Module.finrank K (piece J (d + 1)) =
      Module.finrank K (piece (Submodule.colon J {ℓ}) d) +
        Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) := by
  rw [← finrank_section_range J hJ ℓ hℓ d, add_comm]
  congr 1
  have eq := (timesLinear J ℓ hℓ d).quotKerEquivRange.finrank_eq
  rw [timesLinear_ker] at eq
  exact eq.symm

end

/-- Multiplication by a linear form has full expected rank precisely
when the colon test holds in the source degree. -/
theorem hyperplane_piece_bound {n : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ) :
    Module.finrank K (piece J (d + 1)) ≤
      Module.finrank K (piece J d) + Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) ∧
    (Module.finrank K (piece J (d + 1)) =
      Module.finrank K (piece J d) + Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) ↔
      ∀ p : MvPolynomial (Fin (n + 1)) K, p.IsHomogeneous d → ℓ * p ∈ J → p ∈ J) := by
  let V := homogeneousSubmodule (Fin (n + 1)) K
  let f := timesLinear J ℓ hℓ d
  have rank := finrank_section_range J hJ ℓ hℓ d
  change Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) +
    Module.finrank K ↥(LinearMap.range f) = Module.finrank K (piece J (d + 1)) at rank
  let D := Submodule.comap (V d).subtype (J.restrictScalars K)
  have test (x : ↥(V d)) : x ∈ LinearMap.ker f ↔ ℓ * (x : MvPolynomial _ K) ∈ J := by
    rw [show f = timesLinear J ℓ hℓ d from rfl, timesLinear_ker]
    change x.val ∈ Submodule.colon J {ℓ} ↔ ℓ * x.val ∈ J
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  have inc : D ≤ LinearMap.ker f :=
    fun x hx => (test x).mpr (J.mul_mem_left ℓ (show (x : MvPolynomial _ K) ∈ J from hx))
  have count : Module.finrank K ↥(LinearMap.range f) + Module.finrank K ↥(LinearMap.ker f) =
      Module.finrank K ↥(V d) := f.finrank_range_add_finrank_ker
  have sourceRank : Module.finrank K (piece J d) + Module.finrank K ↥D =
      Module.finrank K ↥(V d) := D.finrank_quotient_add_finrank
  have bound : Module.finrank K ↥D ≤ Module.finrank K ↥(LinearMap.ker f) :=
    Submodule.finrank_mono inc
  refine ⟨by omega, ?_, ?_⟩
  · intro eq p hp h
    have dim : Module.finrank K ↥D = Module.finrank K ↥(LinearMap.ker f) := by omega
    have same : D = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq inc dim
    have member := (test ⟨p, hp⟩).mpr h
    rw [← same] at member
    exact member
  · intro regular
    have same : LinearMap.ker f = D := le_antisymm
      (fun (x : ↥(V d)) hx => regular x.val x.property ((test x).mp hx)) inc
    have dim : Module.finrank K ↥D = Module.finrank K ↥(LinearMap.ker f) := by rw [same]
    omega

theorem finrank_piece_succ_eq_add {n : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1) (d : ℕ)
    (regular : ∀ p : MvPolynomial (Fin (n + 1)) K, p.IsHomogeneous d → ℓ * p ∈ J → p ∈ J) :
    Module.finrank K (piece J (d + 1)) =
      Module.finrank K (piece J d) + Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) := by
  exact (hyperplane_piece_bound J hJ ℓ hℓ d).2.mpr regular

theorem finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp
    (n : ℕ) (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcolon : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K), F.IsHomogeneous d → ℓ * F ∈ J → F ∈ J)
    (d : ℕ) :
    Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (d + 1)) + Module.finrank K (piece J d) =
      Module.finrank K (piece J (d + 1)) := by
  rw [finrank_piece_succ_eq_add J hJ ℓ hℓ d (hcolon d), add_comm]

end MvPolynomial
