/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Linear disjointness from Galois group orders

The splitting field of a separable polynomial is linearly disjoint from
a given finite extension if extending the ground field to that extension
preserves the order of the polynomial's Galois group.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The splitting field of a separable polynomial is linearly disjoint
from a finite extension over which its Galois group has the same order. -/
theorem linearDisjoint_adjoin_rootSet_of_card (E : IntermediateField K Ω)
    [FiniteDimensional K E] {q : K[X]} (hq : q.Separable)
    (hs : (q.map (algebraMap K Ω)).Splits)
    (hc : Nat.card (q.map (algebraMap K E)).Gal = Nat.card q.Gal) :
    (adjoin K (q.rootSet Ω)).LinearDisjoint E := by
  let L := adjoin K (q.rootSet Ω)
  let M := adjoin E (q.rootSet Ω)
  let r := q.map (algebraMap K E)
  have hL : IsSplittingField K L q := adjoin_rootSet_isSplittingField hs
  have hM : IsSplittingField E M r := by
    have hs' : (r.map (algebraMap E Ω)).Splits := by
      unfold r
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E Ω]
      exact hs
    have he := adjoin_rootSet_isSplittingField hs'
    rw [show r.rootSet Ω = q.rootSet Ω from rootSet_map Ω E q] at he
    exact he
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L q
  have hd : Module.finrank E M = Module.finrank K L := by
    rw [(IsSplittingField.algEquiv M r).toLinearEquiv.finrank_eq,
      (IsSplittingField.algEquiv L q).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hq,
      ← Polynomial.Gal.card_of_separable (show r.Separable from hq.map)]
    exact hc
  apply LinearDisjoint.symm
  apply LinearDisjoint.of_finrank_sup
  rw [← restrictScalars_adjoin_eq_sup]
  exact (Module.finrank_mul_finrank K E M).symm.trans (congrArg (Module.finrank K E * ·) hd)

end HilbertianFields
