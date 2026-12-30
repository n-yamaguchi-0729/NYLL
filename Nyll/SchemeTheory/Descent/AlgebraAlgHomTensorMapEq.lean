/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Nyll.SchemeTheory.Descent.AlgebraTensorMapApplyEq

/-! # Descending an algebra map from a tensor product

First descend the restriction to the right factor by the finite
presentation lifting property. The left factor is determined by
linearity over the coefficient ring.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgHomSpreadDirected

open TensorProduct
open Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

open AlgHomSpreadUnique MvPolynomial

include hR in
/-- An algebra map into the tensor product factors at a finite stage. -/
theorem factor_right (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B] (p : A →ₐ[R₀] R ⊗[R₀] B) :
    ∃ i, ∃ q : A →ₐ[R₀] G i ⊗[R₀] B, (mapT B i).comp q = p := by
  let D := Algebra.Presentation.ofFinitePresentation R₀ A
  obtain ⟨i, x, hx⟩ := exists_common_lift f hR B (fun k => p (D.val k))
  let eval := aeval (R := R₀) x
  have comm : (mapT B i).comp eval = p.comp (aeval D.val) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, eval, aeval_X, hx]
  have zero (l) : mapT (R := R) B i (eval (D.relation l)) = 0 := by
    exact (AlgHom.congr_fun comm (D.relation l)).trans
      ((congrArg p (D.aeval_val_relation l)).trans (map_zero p))
  obtain ⟨j, a, vanish⟩ := exists_common_kill f hR B (fun l => eval (D.relation l)) zero
  let u := (stepT f B a).comp eval
  have ker : RingHom.ker (RingHomClass.toRingHom (aeval (R := R₀) D.val)) ≤
      RingHom.ker u.toRingHom := by
    rw [← D.ker_eq_ker_aeval_val, ← D.span_range_relation_eq_ker, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact RingHom.mem_ker.mpr (vanish l)
  refine ⟨j, AlgHom.liftOfSurjective (aeval D.val) D.aeval_val_surjective u ker, ?_⟩
  refine AlgHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := D.aeval_val_surjective z
  exact (congrArg (mapT B j) (AlgHom.liftOfSurjective_apply (aeval D.val)
    D.aeval_val_surjective u ker w)).trans
      ((mapT_stepT f hR B a (eval w)).trans (AlgHom.congr_fun comm w))

end AlgHomSpreadDirected

open AlgHomSpreadDirected
open Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.AlgHomSpreadUnique

theorem _root_.Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    (φ : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (φ₀ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        φ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B)
            (φ₀ x) := by
  let p := (φ.restrictScalars R₀).comp
    (Algebra.TensorProduct.includeRight (R := R₀) (A := R) (B := A))
  obtain ⟨i, q, e⟩ := factor_right f hR A B p
  let u : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft q (fun _ _ => Commute.all _ _)
  refine ⟨i, u, ?_⟩
  suffices (φ.restrictScalars R₀).comp (mapT A i) = (mapT B i).comp (u.restrictScalars R₀)
    from fun z => AlgHom.congr_fun this z
  apply Algebra.TensorProduct.ext
  · refine AlgHom.ext fun x => ?_
    change φ (mapT A i (x ⊗ₜ[R₀] (1 : A))) = mapT B i (u (x ⊗ₜ[R₀] (1 : A)))
    rw [show u (x ⊗ₜ[R₀] (1 : A)) = x ⊗ₜ[R₀] (1 : B) from u.commutes x,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    exact φ.commutes _
  · refine AlgHom.ext fun y => ?_
    change φ (mapT A i ((1 : G i) ⊗ₜ[R₀] y)) = mapT B i (u ((1 : G i) ⊗ₜ[R₀] y))
    have unit : u ((1 : G i) ⊗ₜ[R₀] y) = q y := by
      unfold u
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [unit, Algebra.TensorProduct.map_tmul, map_one]
    exact (AlgHom.congr_fun e y).symm

end Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
