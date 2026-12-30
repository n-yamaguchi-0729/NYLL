/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.CompactSupportExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicShortExactWeights

/-!
# Connecting morphisms with integral coefficients on the bounded site

The coefficient equivalence to the ordinary small étale site is exact.
Use it on a whole short exact sequence, including a morphism of such
sequences, so that the transitions and Frobenius are both natural.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
attribute [local instance] CategoryTheory.Functor.commShiftRightDerivedFunctorPlus
  CategoryTheory.Functor.natTransCommShiftRightDerivedFunctorPlusUnit

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {S T : ShortComplex
      (Sheaf (SmallEtale.topology B X.obj X.property) (ModuleCat.{u + 1} ℤ_[ℓ]))}
    (hS : S.ShortExact)

/-- The integral connecting morphism used in the inverse system. -/
def padicBoundary (i i' : ℤ) (hi : i + 1 = i') :
    (geometricCompactSupportPadicCohomology B X ℓ f j kbar i).obj S.X₃ ⟶
      (geometricCompactSupportPadicCohomology B X ℓ f j kbar i').obj S.X₁ :=
  compactSupportSheafδ ℤ_[ℓ] f j kbar p q hcard
    (hS.map_of_exact (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor)
    i i' hi

/-- Naturality with respect to any change of short exact sequence. -/
theorem padicBoundary_naturality (hT : T.ShortExact) (a : S ⟶ T)
    (i i' : ℤ) (hi : i + 1 = i') :
    (geometricCompactSupportPadicCohomology B X ℓ f j kbar i).map a.τ₃ ≫
      padicBoundary B X ℓ f j kbar p q hcard hT i i' hi =
    padicBoundary B X ℓ f j kbar p q hcard hS i i' hi ≫
      (geometricCompactSupportPadicCohomology B X ℓ f j kbar i').map a.τ₁ := by
  let U := (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor
  exact compactSupportSheafδ_naturality ℤ_[ℓ] f j kbar p q hcard
    (hS.map_of_exact U) (hT.map_of_exact U) (U.mapShortComplex.map a) i i' hi

/-- Exactness at the first coefficient sheaf in the next degree. -/
theorem exact_padicBoundary_map (i i' : ℤ) (hi : i + 1 = i') :
    Function.Exact (padicBoundary B X ℓ f j kbar p q hcard hS i i' hi).hom
      ((geometricCompactSupportPadicCohomology B X ℓ f j kbar i').map S.f).hom :=
  exact_compactSupportSheafδ_map ℤ_[ℓ] f j kbar p q hcard
    (hS.map_of_exact (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor)
    i i' hi

/-- The connecting map commutes with pullback by geometric Frobenius. -/
theorem padicBoundary_frobenius (i i' : ℤ) (hi : i + 1 = i') :
    let φ := canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard
    (geometricCompactSupportPadicCohomologyPullback B X ℓ f j kbar i φ).app S.X₃ ≫
      padicBoundary B X ℓ f j kbar p q hcard hS i i' hi =
    padicBoundary B X ℓ f j kbar p q hcard hS i i' hi ≫
      (geometricCompactSupportPadicCohomologyPullback B X ℓ f j kbar i' φ).app S.X₁ :=
  compactSupportSheafδ_frobenius ℤ_[ℓ] f j kbar p q hcard
    (hS.map_of_exact (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor)
    i i' hi

end EtaleCohomology
