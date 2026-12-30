/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FixedPairing
public import Nyll.EtaleCohomology.Lefschetz.RestrictionGysin

/-!
# The middle-degree argument for hard Lefschetz

This combines the linear algebra of Weil II, 4.1.2 and 4.1.4, using the image
description of 4.1.3. The geometric inputs are explicit in the statement.
-/

public section

namespace EtaleCohomology.Lefschetz

variable {K U V W G : Type*} [Field K] [Group G]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- If restriction identifies its source with the monodromy invariants, semisimplicity
and invariance of the intersection pairing make restriction followed by Gysin bijective. -/
theorem bijective_gysin_comp_restriction_of_invariant_cycles
    (r : U →ₗ[K] V) (g : V →ₗ[K] W) (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (B : LinearMap.BilinForm K V) (hr : Function.Injective r)
    (hadj : ∀ y x, P (g y) x = B y (r x))
    (ρ : Representation K G V) [ρ.IsSemisimpleRepresentation] (hB : B.Nondegenerate)
    (hinv : ∀ σ x y, B (ρ σ x) (ρ σ y) = B x y)
    (hcycles : LinearMap.range r = ρ.invariants) :
    Function.Bijective (g.comp r) := by
  rw [bijective_gysin_comp_restriction_iff r g P B hr hadj, hcycles]
  exact nondegenerate_restrict_invariants ρ B hB hinv

end EtaleCohomology.Lefschetz
