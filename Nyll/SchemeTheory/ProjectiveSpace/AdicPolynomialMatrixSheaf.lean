/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits

public import Nyll.SchemeTheory.ProjectiveSpace.AdicFreeTwistCokernel
public import Nyll.SchemeTheory.ProjectiveSpace.AdicFreeTwistHom
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeLocality
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeQuotient
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialMatrix
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.HomogeneousPolynomialSystem
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Actual sheaves from compatible homogeneous polynomial matrices

A compatible system of fixed-degree homogeneous polynomial matrices
over the positive adic quotients has an actual matrix over the complete
coefficient ring. Form the native sheaf cokernel of that lifted matrix.
Its pullback to every quotient is the original native matrix cokernel,
with the original quotient projections retained.

The constructed sheaf is quasicoherent and of finite type when the
target matrix index is finite. The input here is the actual compatible
matrix system. Producing such uniformly sized compatible presentations
for an arbitrary formal coherent sheaf is a separate geometric step.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (a : Ideal R) [IsAdicComplete a R]
  (n : ℕ) (I J : Type u) (d : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
variable (m : (k : ℕ) → I → J →
    MvPolynomial.homogeneousSubmodule (Fin (n + 1))
      (R ⧸ (a ^ (k + 1))) d)
  (hm : ∀ (k : ℕ) (i : I) (j : J),
    MvPolynomial.map (Ideal.Quotient.factorPow a (Nat.le_succ (k + 1)))
        (m (k + 1) i j).val = (m k i j).val)

/-- The actual homogeneous matrix obtained by lifting every
compatible coefficient and retaining the original matrix indices. -/
def adicPolynomialMatrix : I → J → 𝒜 d := fun i j =>
  MvPolynomial.homogeneousAdicLift a d (fun k => m k i j) (fun k => hm k i j)

/-- The original geometric coefficient map reduces the lifted
matrix to the originally supplied matrix at every adic stage. -/
theorem adicPolynomialMatrix_reduction (k : ℕ) :
    (fun i j => (coeffGradedHom R n (algebraMap R (R ⧸ (a ^ (k + 1))))).gradedAddHom d
      (adicPolynomialMatrix R a n I J d m hm i j)) = m k := by
  funext i j
  apply Subtype.ext
  exact MvPolynomial.homogeneousAdicLift_map a d (fun k => m k i j)
    (fun k => hm k i j) k

variable [Finite J]

local notation "Φ" => polynomialMatrixHom R n I J d (adicPolynomialMatrix R a n I J d m hm)

/-- The lifted matrix presents a quasicoherent module of finite type. -/
theorem adicPolynomialMatrixSheaf_properties :
    SheafOfModules.IsQuasicoherent (R := (Proj 𝒜).ringCatSheaf) (cokernel Φ) ∧
    SheafOfModules.IsFiniteType (R := (Proj 𝒜).ringCatSheaf) (cokernel Φ) :=
  ⟨freeTwistCokernel_quasicoherent R n I J d Φ, freeTwistCokernel_finiteType R n I J d Φ⟩

/-- Stage recovery preserves the quotient map from the free twist. -/
theorem adicPolynomialMatrixSheaf_reduction (k : ℕ) :
    TwistComparison R (R ⧸ a ^ (k + 1)) n I J d Φ
      (polynomialMatrixHom (R ⧸ a ^ (k + 1)) n I J d (m k)) := by
  apply existsTwistComparison
  rw [freeTwistHomPullback_polynomialMatrix]
  exact congrArg (polynomialMatrixHom (R ⧸ a ^ (k + 1)) n I J d)
    (adicPolynomialMatrix_reduction R a n I J d m hm k)

end AlgebraicGeometry.ProjSpace
