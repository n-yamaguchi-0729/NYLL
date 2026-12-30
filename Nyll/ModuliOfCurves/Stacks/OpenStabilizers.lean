/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.GeometricCriterion
public import Nyll.ModuliOfCurves.Stacks.StableStabilizer

/-!
# Geometric stabilizers in the stable range

For smooth pointed curves in the stable range, algebraicity already implies
the existence of an étale presentation, in every characteristic.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open AlgebraicGeometry AlgebraicGeometry.Stack

universe u w

/-- Combine algebraicity with injectivity of reduction on geometric stabilizers. -/
theorem Mgn_DM_iff_algebraic (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)
    (g n : ℕ) (h : 2 < 2 * g + n) :
    IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g n).val ↔
      IsAlgebraicStack.{u, w} B integerBase hZ (Mgn B hZ g n).val := by
  refine ⟨fun h => h.1, fun ha => ?_⟩
  let A : AlgebraicStacks.{u, w} B integerBase hZ := ⟨Mgn B hZ g n, ha⟩
  exact Infinitesimal.DM_of_injective_reduction A fun _ _ _ hk hD x =>
    Mgn_injective_reduction B hZ g n hk hD h x

end Nyll.ModuliOfCurves
