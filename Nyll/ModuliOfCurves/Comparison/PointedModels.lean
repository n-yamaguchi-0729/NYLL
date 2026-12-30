/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.PointedCurves
public import Nyll.ModuliOfCurves.Comparison.LocalModels
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.CostructuredArrow
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Comp

/-!
# Approximation and descent for tests of the base changed moduli stack

The category of test families carrying a map to the ground field is
fibered in groupoids over the original big site. This allows the local
model criterion to be used directly on the actual test category.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace PointedCurves

open FiniteTypeTests

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  (k : Type u) [NormedField k]

local notation "M" => Mgn B hZ g n
local notation "Q" => tests B hZ g n k

/-- The site projection remembers the underlying test scheme. -/
abbrev projection : testsOver B hZ g n k ⥤ BigFppfOver B integerBase hZ :=
  CostructuredArrow.proj (StackCovers.base M) (Spec (.of k)) ⋙ (M).val.p

theorem projection_fibred : (projection B hZ g n k).IsFiberedInGroupoids :=
  Functor.IsFiberedInGroupoids.comp _ _
    (Functor.IsFiberedInGroupoids.costructuredArrow_proj _ _) (M).isFiberedInGroupoids

instance projection_isFibered : (projection B hZ g n k).IsFibered :=
  (projection_fibred B hZ g n k).isFibered

/-- Reduction of algebraic descent to local availability of finite type
affine models and their binary products and equalizers in the stack. -/
theorem restrict_models [HasBinaryProducts (Tests Q)] [HasEqualizers (Tests Q)]
    [PreservesLimitsOfShape (Discrete WalkingPair) (good Q).ι]
    [PreservesLimitsOfShape WalkingParallelPair (good Q).ι]
    (h : Approximation.LocallyModeled (projection B hZ g n k) (good Q)) :
    (Cover.restrict (base Q) (good Q).ι).IsEquivalence :=
  Approximation.restrict_models (projection_fibred B hZ g n k) (good Q) h

end PointedCurves

end Nyll.ModuliOfCurves.Comparison
