/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.PadicBoundary
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicShortExactWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtf

/-!
# The compact-support boundary of an adic short exact sequence

The limit is taken on the nose before extending scalars. Finiteness
is needed on the term immediately preceding the inclusion.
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

/-- Boundary before passage to the inverse limit. -/
def adicBoundary :
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar C i ⟶
      LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar A i' :=
  NatTrans.ofOpSequence
    (fun n => padicBoundary B X ℓ f j kbar p q hcard (hs n) i i' hi)
    (fun n => by
      let v : ShortComplex.mk _ _ (hw (n + 1)) ⟶ ShortComplex.mk _ _ (hw n) :=
        { τ₁ := LAdicSheaf.padicTransition B X ℓ A n
          τ₂ := LAdicSheaf.padicTransition B X ℓ V n
          τ₃ := LAdicSheaf.padicTransition B X ℓ C n
          comm₁₂ := (LAdicSheaf.padicLevelMap_padicTransition a n).symm
          comm₂₃ := (LAdicSheaf.padicLevelMap_padicTransition b n).symm }
      rw [LAdicSheaf.geometricCompactlySupportedCohomologySystem_map_succ,
        LAdicSheaf.geometricCompactlySupportedCohomologySystem_map_succ]
      exact padicBoundary_naturality B X ℓ f j kbar p q hcard (hs (n + 1)) (hs n) v i i' hi)

/-- Compatibility of the system of boundary maps with Frobenius. -/
theorem adicBoundary_frobenius :
    let φ := canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard
    LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar C i φ ≫
        adicBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi =
      adicBoundary B X ℓ f j kbar p q hcard a b hw hs i i' hi ≫
        LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar A i' φ := by
  ext n : 2
  exact padicBoundary_frobenius B X ℓ f j kbar p q hcard (hs n.unop) i i' hi

end EtaleCohomology
