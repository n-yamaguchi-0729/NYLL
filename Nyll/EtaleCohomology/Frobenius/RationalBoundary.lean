/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.AdicBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing

/-!
# Exactness and Frobenius at the top of the sequence on the curve

Use the same integral towers for the boundary and both coefficient
maps. Vanishing above degree two is only invoked for the last arrow.
-/
@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Opposite

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {A V C : LAdicSheaf.{u, u + 1} B X ℓ} (a : A ⟶ V) (b : V ⟶ C)
    (hw : ∀ n, LAdicSheaf.padicLevelMap a n ≫ LAdicSheaf.padicLevelMap b n = 0)
    (hs : ∀ n, (ShortComplex.mk _ _ (hw n)).ShortExact)
    (i i' : ℤ) (hi : i + 1 = i')

/-- The boundary of the short exact sequence, after tensoring the
inverse limit with the fraction field. -/
def rationalBoundary :
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar C i ⟶
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar A i' :=
  (rationalLim.{u + 1} (ℓ := ℓ)).map (adicBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi)

/-- The rational boundary intertwines the geometric Frobenius actions. -/
theorem rationalBoundary_frobenius :
    LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard C i ≫
      rationalBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi =
    rationalBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi ≫
      LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard A i' := by
  have h := congrArg (fun u => (rationalLim.{u + 1} (ℓ := ℓ)).map u)
    (adicBoundary_frobenius B X ℓ f j kbar p q hcard a b hw hs i i' hi)
  simp only [CategoryTheory.Functor.map_comp] at h
  exact h

/-- Exactness at the first term of the next degree. -/
theorem exact_rationalBoundary_map
    (hc : ∀ n, Finite ((geometricCompactSupportPadicCohomology B X ℓ f j kbar i).obj
      (LAdicSheaf.padicLevel B X ℓ C n))) :
    Function.Exact (rationalBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi).hom
      ((rationalLim.{u + 1} (ℓ := ℓ)).map
        (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar a i')).hom :=
  exact_rationalLimMap_of_finite (adicBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi)
    (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar a i')
    (fun n => exact_padicBoundary_map B X ℓ f j kbar p q hcard (hs n.unop) i i' hi)
    (fun n => hc n.unop)

/-- Exactness immediately before the rational connecting morphism. -/
theorem exact_map_rationalBoundary
    (hv : ∀ n, Finite ((geometricCompactSupportPadicCohomology B X ℓ f j kbar i).obj
      (LAdicSheaf.padicLevel B X ℓ V n))) :
    Function.Exact ((rationalLim.{u + 1} (ℓ := ℓ)).map
        (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar b i)).hom
      (rationalBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi).hom :=
  exact_rationalLimMap_of_finite
    (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar b i)
    (adicBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi)
    (fun n => exact_compactSupportSheafδ ℤ_[ℓ] f j kbar p q hcard
      ((hs n.unop).map_of_exact
        (SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{u + 1} ℤ_[ℓ])).functor) i i' hi)
    (fun n => hv n.unop)

include hcard hs in
/-- The top cohomology of the quotient is a quotient of the top
cohomology of the middle term on a smooth curve. -/
theorem surjective_two_rationalCohomologyMap [LocallyOfFiniteType f] [QuasiCompact f]
    [SmoothOfRelativeDimension 1 f]
    [IsAlgClosure k kbar]
    (hv : ∀ n, Finite ((geometricCompactSupportPadicCohomology B X ℓ f j kbar 2).obj
      (LAdicSheaf.padicLevel B X ℓ V n))) :
    Function.Surjective ((rationalLim.{u + 1} (ℓ := ℓ)).map
      (LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f j kbar b 2)).hom := by
  have := LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_of_two_lt
    B X ℓ f j kbar A 3 (by decide)
  intro x
  exact (exact_map_rationalBoundary B X ℓ f j kbar p q hcard a b hw hs 2 3
    (by decide) hv x).mp (Subsingleton.elim _ _)

end EtaleCohomology
