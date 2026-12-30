/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialMatrix
public import Nyll.SchemeTheory.ProjectiveSpace.PolynomialHomPullback
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.HomogeneousPolynomialSystem
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Recovery of compatible native free-to-twist morphisms

Consider original native sheaf morphisms from a fixed free sheaf to
a fixed finite free twist over every positive adic quotient. Their
compatibility is expressed by the actual transported scheme pullback.
The proved coefficient calculation turns that compatibility into
compatibility of their original homogeneous polynomial entries.

Completeness then constructs one native morphism over the original
ring. Its actual reduction is the given morphism at every stage, and
separatedness proves uniqueness. No compatible polynomial matrices or
lifted morphism are included as extra assumptions.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules
open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (a : Ideal R) (n : ℕ)
  (I J : Type u) [Finite J] (d : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

section MatrixLifting

variable {X : Type u} {Y : ℕ → Type u}
  (t : ∀ k, Y (k + 1) → Y k) (r : X → ∀ k, Y k)

/-- Coordinatewise unique lifting gives an equivalence with compatible families.
The second component records the reduction map without unfolding the chosen inverse. -/
def matrixLiftingEquiv
    (E : X ≃ (I → J → 𝒜 d))
    (e : ∀ k, Y k ≃ (I → J →
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (R ⧸ a ^ (k + 1)) d))
    (ht : ∀ k (y : Y (k + 1)) i j, (e k (t k y) i j).val =
      MvPolynomial.map (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1)))
        (e (k + 1) y i j).val)
    (hr : ∀ k (x : X) i j, (e k (r x k) i j).val =
      MvPolynomial.map (Ideal.Quotient.mk (a ^ (k + 1))) (E x i j).val)
    [IsAdicComplete a R] :
    { iso : X ≃ { y : ∀ k, Y k // ∀ k, t k (y (k + 1)) = y k } //
      ∀ x k, (iso x).val k = r x k } := by
  let red (x : X) : { y : ∀ k, Y k // ∀ k, t k (y (k + 1)) = y k } := by
    refine ⟨r x, fun k => (e k).injective ?_⟩
    funext i j
    apply Subtype.ext
    rw [ht, hr, hr, MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]
  refine ⟨Equiv.ofBijective red ?_, fun _ _ => rfl⟩
  rw [Function.bijective_iff_existsUnique]
  intro φ
  let m := fun k => e k (φ.val k)
  have compatible (k : ℕ) (i : I) (j : J) :
      MvPolynomial.map (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1)))
        (m (k + 1) i j).val = (m k i j).val :=
    (ht k (φ.val (k + 1)) i j).symm.trans
      (congrArg (fun y => (e k y i j).val) (φ.property k))
  obtain ⟨z, hz, unique⟩ :=
    MvPolynomial.existsUnique_homogeneous_adic_matrix_lift a d I J m compatible
  refine ⟨E.symm z, ?_, ?_⟩
  · apply Subtype.ext
    funext k
    apply (e k).injective
    funext i j
    apply Subtype.ext
    exact (hr k (E.symm z) i j).trans
      ((congrArg (fun w : I → J → 𝒜 d =>
        MvPolynomial.map (Ideal.Quotient.mk (a ^ (k + 1))) (w i j).val)
        (E.apply_symm_apply z)).trans (hz k i j))
  · intro ψ hψ
    apply E.injective
    rw [E.apply_symm_apply]
    apply unique
    intro k i j
    exact (hr k ψ i j).symm.trans (congrArg (fun y => (e k y i j).val)
      (congrFun (congrArg Subtype.val hψ) k))

end MatrixLifting

/-- Compatible sections of an inverse sequence of types. -/
def compatibleSections (Y : ℕ → Type u) (t : ∀ k, Y (k + 1) → Y k) : Type u :=
  { y : ∀ k, Y k // ∀ k, t k (y (k + 1)) = y k }

section Transport

variable (H : ∀ (B : Type u) [CommRing B], Type u)
    (T : ∀ (B C : Type u) [CommRing B] [CommRing C], (B →+* C) → H B → H C)

/-- Sections of the tower obtained by reducing a family of presentations. -/
def presentationSections : Type u :=
  compatibleSections (fun k => H (R ⧸ a ^ (k + 1)))
    (fun k => T _ _ (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1))))

/-- A comparison with the limit that identifies every projection. -/
def presentationComparison : Type u :=
  { e : H R ≃ presentationSections R a H T //
    ∀ φ k, (e φ).val k = T R _ (Ideal.Quotient.mk (a ^ (k + 1))) φ }

theorem presentationComparison_reduction (e : presentationComparison R a H T)
    (φ : presentationSections R a H T) (k : ℕ) :
    T R _ (Ideal.Quotient.mk (a ^ (k + 1))) (e.val.symm φ) = φ.val k :=
  (e.property (e.val.symm φ) k).symm.trans
    (congrFun (congrArg Subtype.val (e.val.apply_symm_apply φ)) k)

variable (E : ∀ (B : Type u) [CommRing B],
    H B ≃ (I → J → MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B d))

/-- Apply a coefficient map using coordinates on the presenting morphisms. -/
def transportPresentation (B C : Type u) [CommRing B] [CommRing C] (g : B →+* C) (x : H B) :
    H C :=
  (E C).symm fun i j => (coeffGradedHom B n g).gradedAddHom d (E B x i j)

/-- The matrix lifting equivalence transported through the coordinates. -/
def liftPresentations [IsAdicComplete a R] :
    presentationComparison R a H (transportPresentation n I J d H E) := by
  have entry (B C : Type u) [CommRing B] [CommRing C] (g : B →+* C) (x : H B) (i : I) (j : J) :
      (E C (transportPresentation n I J d H E B C g x) i j).val =
        MvPolynomial.map g (E B x i j).val := by
    rw [transportPresentation, Equiv.apply_symm_apply]
    rfl
  exact matrixLiftingEquiv R a n I J d (Y := fun k => H (R ⧸ a ^ (k + 1)))
    (fun k => transportPresentation n I J d H E _ _
      (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1))))
    (fun φ k => transportPresentation n I J d H E R _ (Ideal.Quotient.mk (a ^ (k + 1))) φ)
    (E R) (fun k => E (R ⧸ a ^ (k + 1)))
    (fun k => entry _ _ (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1))))
    (fun k => entry R _ (Ideal.Quotient.mk (a ^ (k + 1))))

end Transport

/-- Compatible native morphisms over the positive adic stages. -/
def adicFreeTwistHomSections : Type u :=
  presentationSections R a (fun B _ => FreeTwistHom B n I J d)
    (transportPresentation n I J d (fun B _ => FreeTwistHom B n I J d)
      (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d))

variable [IsAdicComplete a R]

/-- The equivalence with compatible families, with its reduction formula. -/
def adicFreeTwistHomComparison :
    presentationComparison R a (fun B _ => FreeTwistHom B n I J d)
      (transportPresentation n I J d (fun B _ => FreeTwistHom B n I J d)
        (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d)) :=
  liftPresentations R a n I J d (fun B _ => FreeTwistHom B n I J d)
    (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d)

end AlgebraicGeometry.ProjSpace
