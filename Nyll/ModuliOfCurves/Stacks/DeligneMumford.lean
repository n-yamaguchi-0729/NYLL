/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.OpenStabilizers
public import Nyll.ModuliOfCurves.Stacks.GenusOpen
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.CurvesArtinInputs

/-!
# The Deligne–Mumford property of the smooth pointed moduli stack

We use algebraicity from the smooth genus locus and the ordered
configuration family. Geometric stabilizers are unramified by the
vanishing of vector fields fixing the labels. This includes genus zero
with at least three markings and genus one with at least one marking.
-/

public section

namespace Nyll.ModuliOfCurves

open AlgebraicGeometry AlgebraicGeometry.Stack AlgebraicGeometry.C1590Private

universe u w

/-- The stack of smooth proper curves of genus `g` with `n` pairwise disjoint ordered
sections is an algebraic stack over the integers, without a stability restriction. -/
theorem Mgn_algebraic (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ) :
    IsAlgebraicStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  Mgn_of_curves B hZ (isAlgebraicStack_curvesFiberedCategory.{u, w} B hZ) g n

/-- The stack of smooth proper geometrically connected curves of genus
`g` with `n` ordered disjoint sections is Deligne–Mumford over the
integers whenever `2g - 2 + n > 0`. -/
theorem Mgn_DM (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)
    (g n : ℕ) (h : 2 < 2 * g + n) :
    IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  (Mgn_DM_iff_algebraic B hZ g n h).mpr (Mgn_algebraic.{u, w} B hZ g n)

end Nyll.ModuliOfCurves
