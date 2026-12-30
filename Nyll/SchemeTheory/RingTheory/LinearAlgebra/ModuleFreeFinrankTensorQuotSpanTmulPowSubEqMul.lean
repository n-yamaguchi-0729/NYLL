/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Dimension.Free
public import StacksFrontier.AlgebraicGeometry.SemilocalFibre.Basic

import Nyll.SchemeTheory.RingTheory.LinearAlgebra.AlgebraLevelSetFiniteFreeFinrank

/-!
# Finite free fibres of a power

Present the power fibre by adding a variable for a root and eliminating it by a
linear relation. A basis over the root algebra then gives a basis over the original
local ring by multiplication with the power basis.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_free_and_finrank_tensorProduct_quot_span_tmul_pow_sub_eq_mul
universe u

open scoped TensorProduct _root_.Polynomial

namespace LevelPow

section BaseChange

variable (R : Type u) [CommRing R] (S₁ S₂ : Type u) [CommRing S₁] [CommRing S₂]
  [Algebra R S₁] [Algebra R S₂] [Algebra S₁ S₂] [IsScalarTower R S₁ S₂]
  (A : Type u) [CommRing A] [Algebra R A] (a : A) (s₁ : S₁)

theorem map_relation :
    Algebra.TensorProduct.rTensor A (Algebra.ofId S₁ S₂)
      ((1 : S₁) ⊗ₜ[R] a - s₁ ⊗ₜ[R] (1 : A)) =
    (1 : S₂) ⊗ₜ[R] a - algebraMap S₁ S₂ s₁ ⊗ₜ[R] (1 : A) := by
  rw [map_sub]
  change (algebraMap S₁ S₂ 1) ⊗ₜ[R] a - algebraMap S₁ S₂ s₁ ⊗ₜ[R] (1 : A) = _
  rw [map_one]

/-- The scalar-linear equivalence identifying base change of the relation quotient with the
quotient by the scalar-extended relation. -/
noncomputable def baseChangeEquiv :
    S₂ ⊗[S₁] (S₁ ⊗[R] A ⧸ Ideal.span {(1 : S₁) ⊗ₜ[R] a - s₁ ⊗ₜ[R] (1 : A)})
      ≃ₗ[S₂] (S₂ ⊗[R] A ⧸ Ideal.span {(1 : S₂) ⊗ₜ[R] a - algebraMap S₁ S₂ s₁ ⊗ₜ[R] (1 : A)}) :=
  AlgEquiv.toLinearEquiv (R := S₂)
    (A₁ := S₂ ⊗[S₁] (S₁ ⊗[R] A ⧸ Ideal.span {(1 : S₁) ⊗ₜ[R] a - s₁ ⊗ₜ[R] (1 : A)}))
    (A₂ := S₂ ⊗[R] A ⧸ Ideal.span {(1 : S₂) ⊗ₜ[R] a - algebraMap S₁ S₂ s₁ ⊗ₜ[R] (1 : A)})
    ((Algebra.tensorQuotientTensorEquiv S₂
        ((1 : S₁) ⊗ₜ[R] a - s₁ ⊗ₜ[R] (1 : A))).trans
      (Ideal.quotientEquivAlgOfEq S₂
        (congrArg (fun t : S₂ ⊗[R] A => Ideal.span {t})
          (map_relation R S₁ S₂ A a s₁))))

@[scoped simp] theorem baseChangeEquiv_tmul_mk (x : S₂) (p : S₁ ⊗[R] A) :
    baseChangeEquiv R S₁ S₂ A a s₁ (x ⊗ₜ[S₁] Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Algebra.TensorProduct.cancelBaseChange R S₁ S₂ S₂ A (x ⊗ₜ[S₁] p)) := by
  induction p using TensorProduct.inductionOn with
  | tmul y z =>
    simp only [baseChangeEquiv, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply,
      Algebra.tensorQuotientTensorEquiv_tmul, Ideal.quotientEquivAlgOfEq_mk,
      Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_comm]
  | add p q hp hq =>
    simp only [map_add, TensorProduct.tmul_add, hp, hq]

end BaseChange

end LevelPow


noncomputable section
namespace LevelPow
namespace Pow

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
  (a : A) (n : ℕ) (s : S)
  (S' : Type u) [CommRing S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
  (h : IsAdjoinRoot S' (Polynomial.X ^ n - Polynomial.C s : S[X]))

local notation "II" => (Ideal.span {(1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)} : Ideal (S ⊗[R] A))
local notation "JJ" => (Ideal.span {(1 : S') ⊗ₜ[R] a - h.root ⊗ₜ[R] (1 : A)} : Ideal (S' ⊗[R] A))

theorem root_pow : h.root ^ n = algebraMap S S' s := by
  have relation := h.map_self
  rw [map_sub, map_pow, h.map_X, sub_eq_zero] at relation
  exact relation.trans (h.map.commutes s)

/-- Evaluation on the second factor of a linear fibre. -/
def fibrePoint (B : Type u) [CommRing B] [Algebra R B] (b : B) :
    A →ₐ[R] (B ⊗[R] A ⧸ Ideal.span {(1 : B) ⊗ₜ[R] a - b ⊗ₜ[R] (1 : A)}) :=
  (IsScalarTower.toAlgHom R (B ⊗[R] A) _).comp Algebra.TensorProduct.includeRight

theorem fibrePoint_coord (B : Type u) [CommRing B] [Algebra R B] (b : B) :
    fibrePoint R A a B b a = algebraMap B _ b := by
  apply Ideal.Quotient.eq.mpr
  exact Ideal.mem_span_singleton_self _

theorem annihilates {B D : Type u} [CommRing B] [CommRing D]
    [Algebra S B] [Algebra S D] (g : B →ₐ[S] D) (z : B) (hz : g z = 0) :
    ∀ b ∈ Ideal.span {z}, g b = 0 :=
  fun _ hb => (Ideal.span_singleton_le_iff_mem (RingHom.ker g.toRingHom)).mpr hz hb

/-- The canonical map from the original algebra to the quotient after adjoining the root. -/
def gA : A →ₐ[R] (S' ⊗[R] A ⧸ JJ) := fibrePoint R A a S' h.root

omit [Algebra R S] [IsScalarTower R S S'] in
theorem gA_apply (x : A) : gA R S A a n s S' h x = Ideal.Quotient.mk JJ ((1 : S') ⊗ₜ[R] x) := rfl
omit [Algebra R S] [IsScalarTower R S S'] in
theorem mk_one_tmul_a :
    Ideal.Quotient.mk JJ ((1 : S') ⊗ₜ[R] a) = Algebra.ofId S' (S' ⊗[R] A ⧸ JJ) h.root :=
  fibrePoint_coord R A a S' h.root

/-- The tensor-product map into the quotient after adjoining the root. -/
def ψ₀ : S ⊗[R] A →ₐ[S] (S' ⊗[R] A ⧸ JJ) :=
  (IsScalarTower.toAlgHom S (S' ⊗[R] A) _).comp
    (Algebra.TensorProduct.rTensor A (Algebra.ofId S S'))

theorem ψ₀_one_tmul (x : A) : ψ₀ R S A a n s S' h ((1 : S) ⊗ₜ[R] x) = gA R S A a n s S' h x := by
  change Ideal.Quotient.mk JJ ((algebraMap S S' 1) ⊗ₜ[R] x) = _
  rw [map_one, gA_apply]

theorem ψ₀_tmul_one (c : S) : ψ₀ R S A a n s S' h (c ⊗ₜ[R] (1 : A)) = Algebra.ofId S (S' ⊗[R] A ⧸
  JJ) c := (ψ₀ R S A a n s S' h).commutes c

theorem gA_pow_eq : gA R S A a n s S' h (a ^ n) = Algebra.ofId S (S' ⊗[R] A ⧸ JJ) s := by
  rw [map_pow]
  change fibrePoint R A a S' h.root a ^ n = algebraMap S _ s
  rw [fibrePoint_coord, ← map_pow, root_pow, ← IsScalarTower.algebraMap_apply]

theorem ψ₀_rel : ψ₀ R S A a n s S' h ((1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)) = 0 := by
  rw [map_sub, sub_eq_zero, ψ₀_tmul_one]
  exact (ψ₀_one_tmul R S A a n s S' h _).trans (gA_pow_eq R S A a n s S' h)

theorem ψ₀_ker : ∀ z ∈ II, ψ₀ R S A a n s S' h z = 0 :=
  annihilates S (ψ₀ R S A a n s S' h) _ (ψ₀_rel R S A a n s S' h)

/-- The induced map from the power-relation quotient to the root-relation quotient. -/
def Φ : (S ⊗[R] A ⧸ II) →ₐ[S] (S' ⊗[R] A ⧸ JJ) :=
  Ideal.Quotient.liftₐ II (ψ₀ R S A a n s S' h) (ψ₀_ker R S A a n s S' h)

theorem Φ_mk (z : S ⊗[R] A) : Φ R S A a n s S' h (Ideal.Quotient.mk _ z) = ψ₀ R S A a n s S' h z :=
  rfl

/-- The canonical map from the original algebra to the power-relation quotient. -/
def gA' : A →ₐ[R] (S ⊗[R] A ⧸ II) := fibrePoint R A (a ^ n) S s

theorem gA'_apply (x : A) : gA' R S A a n s x = Ideal.Quotient.mk II ((1 : S) ⊗ₜ[R] x) := rfl

/-- The residue class of the distinguished algebra element in the power-relation quotient. -/
abbrev abar : S ⊗[R] A ⧸ II := gA' R S A a n s a

theorem abar_root : Polynomial.aeval (abar R S A a n s) (Polynomial.X ^ n - Polynomial.C s : S[X])
  = 0 := by
  rw [map_sub, sub_eq_zero, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, abar, ← map_pow]
  exact fibrePoint_coord R A (a ^ n) S s

/-- The map from the root extension sending its root to the distinguished residue class. -/
def fS' : S' →ₐ[S] (S ⊗[R] A ⧸ II) := h.liftHom _ (abar_root R S A a n s)

omit [Algebra R S'] [IsScalarTower R S S'] in
theorem fS'_root : fS' R S A a n s S' h h.root = abar R S A a n s := h.liftHom_root _

/-- The tensor-product map back to the power-relation quotient. -/
def χ₀ : S' ⊗[R] A →ₐ[S] (S ⊗[R] A ⧸ II) := Algebra.TensorProduct.lift (fS' R S A a n s S' h)
    (fibrePoint R A (a ^ n) S s) (fun _ _ => Commute.all _ _)

theorem χ₀_one_tmul (x : A) : χ₀ R S A a n s S' h ((1 : S') ⊗ₜ[R] x) = gA' R S A a n s x := by
  rw [χ₀, Algebra.TensorProduct.lift_tmul, map_one, one_mul, gA']

theorem χ₀_tmul_one (c : S') : χ₀ R S A a n s S' h (c ⊗ₜ[R] (1 : A)) = fS' R S A a n s S' h c := by
  rw [χ₀, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem χ₀_rel : χ₀ R S A a n s S' h ((1 : S') ⊗ₜ[R] a - h.root ⊗ₜ[R] (1 : A)) = 0 := by
  rw [map_sub, sub_eq_zero, χ₀_tmul_one, fS'_root]
  exact χ₀_one_tmul R S A a n s S' h a

theorem χ₀_ker : ∀ z ∈ JJ, χ₀ R S A a n s S' h z = 0 :=
  annihilates S (χ₀ R S A a n s S' h) _ (χ₀_rel R S A a n s S' h)

/-- The induced map from the root-relation quotient to the power-relation quotient. -/
def Ψ : (S' ⊗[R] A ⧸ JJ) →ₐ[S] (S ⊗[R] A ⧸ II) :=
  Ideal.Quotient.liftₐ JJ (χ₀ R S A a n s S' h) (χ₀_ker R S A a n s S' h)

theorem Ψ_mk (z : S' ⊗[R] A) : Ψ R S A a n s S' h (Ideal.Quotient.mk _ z) = χ₀ R S A a n s S' h z
  := rfl

theorem algHom_ext_root {T : Type u} [Semiring T] [Algebra S T] (f₁ f₂ : S' →ₐ[S] T) (hf : f₁
  h.root = f₂ h.root) :
    f₁ = f₂ := by
  have agree : f₁.comp h.map = f₂.comp h.map := Polynomial.algHom_ext hf
  exact AlgHom.ext fun x => by
    obtain ⟨p, rfl⟩ := h.map_surjective x
    exact DFunLike.congr_fun agree p

/-- Endomorphisms of the root fibre are determined on the original algebra.
The image of the root itself is forced by the fibre equation. -/
private theorem rigid (F : (S' ⊗[R] A ⧸ JJ) →ₐ[S] (S' ⊗[R] A ⧸ JJ))
    (fixes : ∀ x, F (gA R S A a n s S' h x) = gA R S A a n s S' h x) :
    F = AlgHom.id S _ := by
  apply Ideal.Quotient.algHom_ext
  apply Algebra.TensorProduct.ext
  · apply algHom_ext_root S n s S' h
    change F (Algebra.ofId S' _ h.root) = Algebra.ofId S' _ h.root
    rw [← mk_one_tmul_a]
    exact fixes a
  · exact AlgHom.ext fixes

theorem Φ_Ψ : (Φ R S A a n s S' h).comp (Ψ R S A a n s S' h) = AlgHom.id S _ := by
  apply rigid R S A a n s S' h
  intro x
  rw [AlgHom.comp_apply, gA_apply, Ψ_mk, χ₀_one_tmul, gA'_apply, Φ_mk, ψ₀_one_tmul,
    gA_apply]

theorem Ψ_Φ : (Ψ R S A a n s S' h).comp (Φ R S A a n s S' h) = AlgHom.id S _ := by
  apply Ideal.Quotient.algHom_ext
  apply Algebra.TensorProduct.ext'
  intro c x
  change Ψ R S A a n s S' h (Φ R S A a n s S' h (Ideal.Quotient.mk II (c ⊗ₜ[R] x))) =
    Ideal.Quotient.mk II (c ⊗ₜ[R] x)
  have split : Ideal.Quotient.mk II (c ⊗ₜ[R] x) = c • gA' R S A a n s x := by
    change Ideal.Quotient.mkₐ S II (c ⊗ₜ[R] x) =
      c • Ideal.Quotient.mkₐ S II ((1 : S) ⊗ₜ[R] x)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, gA'_apply, Φ_mk, ψ₀_one_tmul, gA_apply, Ψ_mk,
    χ₀_one_tmul, gA'_apply]

end Pow


/-- The equivalence between imposing a power relation and adjoining its root before imposing a
linear relation. -/
def powEquiv (R S A : Type u) [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    (a : A) (n : ℕ) (s : S)
    (S' : Type u) [CommRing S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    (h : IsAdjoinRoot S' (Polynomial.X ^ n - Polynomial.C s : S[X])) :
    (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)}) ≃ₐ[S]
      (S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - h.root ⊗ₜ[R] (1 : A)}) :=
  AlgEquiv.ofAlgHom (Pow.Φ R S A a n s S' h) (Pow.Ψ R S A a n s S' h) (Pow.Φ_Ψ R S A a n s S' h)
    (Pow.Ψ_Φ R S A a n s S' h)

end LevelPow

end


namespace LevelPow

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] (a : A)

open AlgebraicCurves.Foundations.Polynomial.Proofs in
theorem finite_levelSet (hfin : (Polynomial.aeval a : R[X] →ₐ[R] A).toRingHom.Finite)
    (T : Type u) [CommRing T] [Algebra R T] (t : T) :
    Module.Finite T (T ⊗[R] A ⧸ Ideal.span {(1 : T) ⊗ₜ[R] a - t ⊗ₜ[R] (1 : A)}) := by
  let : Algebra R[X] A := (Polynomial.aeval a : R[X] →ₐ[R] A).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq fun r =>
      ((Polynomial.aeval a : R[X] →ₐ[R] A).commutes r).symm
  let : Algebra R[X] T := (Polynomial.aeval t : R[X] →ₐ[R] T).toRingHom.toAlgebra
  have : IsScalarTower R R[X] T :=
    IsScalarTower.of_algebraMap_eq fun r =>
      ((Polynomial.aeval t : R[X] →ₐ[R] T).commutes r).symm
  have : Module.Finite R[X] A := hfin
  let e := Algebra_levelSet_finite_free_finrank_of_flat_polynomial.U4b.levelSetEquiv R A T a t
    (Polynomial.aeval_X a) (Polynomial.aeval_X t)
  exact Module.Finite.equiv e.toLinearEquiv.symm

theorem flat_levelSet (m : ℕ)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) = m)
    (S' : Type u) [CommRing S'] [Algebra R S'] (y : S') :
    Module.Flat S' (S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}) := by
  set L := S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}
  apply Module.flat_of_isLocalized_maximal (R := S') (S := S') (M := L)
    (Mₚ := fun P _ => Localization.AtPrime P ⊗[S'] L)
    (f := fun P _ => TensorProduct.mk S' (Localization.AtPrime P) L 1)
  intro P hP
  let T := Localization.AtPrime P
  obtain ⟨-, hfree, -⟩ := h T (algebraMap S' T y)
  have := hfree
  have : Module.Flat T (T ⊗[R] A ⧸ Ideal.span {(1 : T) ⊗ₜ[R] a - algebraMap S' T y ⊗ₜ[R] (1 : A)})
    :=
    Module.Flat.of_projective
  have : Module.Flat S' (T ⊗[R] A ⧸ Ideal.span {(1 : T) ⊗ₜ[R] a - algebraMap S' T y ⊗ₜ[R] (1 : A)})
    :=
    Module.Flat.trans S' T _
  exact Module.Flat.of_linearEquiv ((baseChangeEquiv R S' T A a y).restrictScalars S')

theorem finite_free_finrank_over_base (m : ℕ) (hfin : (Polynomial.aeval a : R[X] →ₐ[R]
  A).toRingHom.Finite)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) = m)
    (S S' : Type u) [CommRing S] [CommRing S'] [IsLocalRing S] [Algebra R S] [Algebra R S']
      [Algebra S S']
    [IsScalarTower R S S'] [Module.Free S S'] [Module.Finite S S'] (y : S') :
    Module.Finite S (S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}) ∧
    Module.Free S (S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}) ∧
    Module.finrank S (S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}) = Module.finrank
      S S' * m := by
  classical
  set L := S' ⊗[R] A ⧸ Ideal.span {(1 : S') ⊗ₜ[R] a - y ⊗ₜ[R] (1 : A)}
  have : Module.Finite S' L := finite_levelSet a hfin S' y
  have : Module.Flat S' L := flat_levelSet a m h S' y
  have : Finite (MaximalSpectrum S') :=
    Stacks.RingTheory.SemilocalModuleFinite.finite_maximalSpectrum_of_moduleFinite_of_isLocalRing
      S S'
  have rk : ∀ P : MaximalSpectrum S',
      Module.finrank (S' ⧸ P.asIdeal) ((S' ⧸ P.asIdeal) ⊗[S'] L) = m := by
    intro P
    have := P.isMaximal
    let : Field (S' ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    obtain ⟨-, -, hrk⟩ := h (S' ⧸ P.asIdeal) (Ideal.Quotient.mk P.asIdeal y)
    rw [← hrk]
    exact (baseChangeEquiv R S' (S' ⧸ P.asIdeal) A a y).finrank_eq
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq S' L m rk
  let basis := (Module.finBasis S S').smulTower b
  refine ⟨Module.Finite.of_basis basis, Module.Free.of_basis basis, ?_⟩
  rw [Module.finrank_eq_card_basis basis, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end LevelPow


open LevelPow in
theorem _root_.Module.free_and_finrank_tensorProduct_quot_span_tmul_pow_sub_eq_mul
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (a : A) (m n : ℕ) (hn : 1 ≤ n)
    (hfin : (Polynomial.aeval a : R[X] →ₐ[R] A).toRingHom.Finite)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] a - s ⊗ₜ[R] (1 : A)}) = m)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S) :
    Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] (a ^ n) - s ⊗ₜ[R] (1 : A)}) =
        n * m := by
  let P : S[X] := Polynomial.X ^ n - Polynomial.C s
  let root := AdjoinRoot.isAdjoinRootMonic P (Polynomial.monic_X_pow_sub_C s (by omega))
  have : Module.Finite S (AdjoinRoot P) := root.finite
  have : Module.Free S (AdjoinRoot P) := Module.Free.of_basis root.basis
  obtain ⟨finite, free, rank⟩ :=
    finite_free_finrank_over_base a m hfin h S (AdjoinRoot P) root.root
  let iso := (powEquiv R S A a n s _ root.toIsAdjoinRoot).toLinearEquiv.symm
  refine ⟨Module.Finite.equiv iso, Module.Free.of_equiv iso, ?_⟩
  exact iso.finrank_eq.symm.trans (rank.trans
    (congrArg (· * m) (root.finrank.trans (Polynomial.natDegree_X_pow_sub_C s))))

end Module_free_and_finrank_tensorProduct_quot_span_tmul_pow_sub_eq_mul
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
