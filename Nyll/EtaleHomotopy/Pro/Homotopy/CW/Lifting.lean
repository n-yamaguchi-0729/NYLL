/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Testing lifting properties against realized monomorphisms

The realization adjunction and the cellular presentation of simplicial
monomorphisms reduce the test to the realized simplex boundaries.
-/

@[expose] public section

open CategoryTheory

universe u

namespace EtaleHomotopy.CW

/-- A map lifting against every realized boundary inclusion lifts
against every realized simplicial monomorphism. -/
theorem lifting {E Z : TopCat.{u}} {p : E ⟶ Z}
    (h : ∀ n : ℕ, HasLiftingProperty (Cell.inclusion n) p)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] : HasLiftingProperty (SSet.toTop.map i) p := by
  have he : (MorphismProperty.monomorphisms SSet.{u}).rlp (TopCat.toSSet.map p) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp (h n)
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).mpr (he i inferInstance)

end EtaleHomotopy.CW
