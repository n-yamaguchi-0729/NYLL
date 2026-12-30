/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRingRegular
import StacksFrontier.RingTheory.GeometricallyReduced.Basic

/-!
# The reduced Cartier divisor in a Kummer cover

For a positive exponent, the root of `X ^ n - f` is a nonzerodivisor if
`f` is. If `A / (f)` is reduced, the ideal of that root is radical. Thus
the root defines a reduced Cartier divisor on the Kummer cover, even when
the ambient base is not a domain and the divisor is reducible.

These are algebraic inputs to the local ramification analysis of Stacks
Project, Example 58.31.4 (tag `0EYF`):
https://stacks.math.columbia.edu/tag/0EYF
-/

@[expose] public section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u

/-- The root ideal is radical precisely when the original principal
divisor is reduced; no primality of the radicand is required. -/
theorem isRadical_span_adjoinRoot_root_iff_reduced_quotient
    {A : Type u} [CommRing A] {n : ℕ} (hn : 0 < n) (f : A) :
    (Ideal.span ({AdjoinRoot.root (X ^ n - C f)} :
      Set (AdjoinRoot (X ^ n - C f)))).IsRadical ↔
      IsReduced (A ⧸ Ideal.span ({f} : Set A)) := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  let e := Stacks.CyclicCover.quotRootEquiv f hn.ne'
  exact ⟨isReduced_of_ringEquiv e.symm, isReduced_of_ringEquiv e⟩

end EtaleFundamentalGroups.Kummer
