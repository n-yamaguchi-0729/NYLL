/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteCupComparison
public import Nyll.EtaleCohomology.Classical.FiniteCupKernel
public import Nyll.EtaleCohomology.Duality.DisjointSupport
public import Nyll.EtaleCohomology.Classical.AdicCupPullback

/-!
# Vanishing of cups on the inverse limit with disjoint supports
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {X Y U : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (ℓ : ℕ) [Fact ℓ.Prime] {a b c : ℕ} (h : a + b = c)

include hij

/-- The ordinary cup of classes supported in complementary parts vanishes at
each finite level, with the left factor trivial on the closed subscheme. -/
theorem finiteLevelCup_eq_zero_of_openComplement (r : ℕ)
    (x : finiteLevelCohomology X ℓ r a) (y : finiteLevelCohomology X ℓ r b)
    (hx : finiteLevelCohomologyPullback ℓ i r a x = 0)
    (hy : finiteLevelCohomologyPullback ℓ j r b y = 0) :
    finiteLevelCup X ℓ r a b c h x y = 0 := by
  apply (finiteLevelYonedaEquiv X ℓ r c).injective
  rw [finiteLevelYonedaEquiv_cup, map_zero]
  exact ext_comp_eq_zero_of_openComplement _ i j hij h _ _
    (finiteLevelYonedaEquiv_inverseImage_eq_zero i ℓ r a x hx)
    (finiteLevelYonedaEquiv_inverseImage_eq_zero j ℓ r b y hy)

/-- The integral cup inherits the disjoint support property by projection. -/
theorem ellAdicCup_eq_zero_of_openComplement (x : ellAdicCohomology X ℓ a)
    (y : ellAdicCohomology X ℓ b) (hx : ellAdicCohomologyPullback ℓ i a x = 0)
    (hy : ellAdicCohomologyPullback ℓ j b y = 0) :
    ellAdicCup X ℓ a b c h x y = 0 := by
  apply ellAdicCohomology_ext X ℓ c
  intro r
  rw [ellAdicProjection_cup, map_zero]
  apply finiteLevelCup_eq_zero_of_openComplement i j hij ℓ h r
  · rw [← ellAdicProjection_pullback, hx, map_zero]
  · rw [← ellAdicProjection_pullback, hy, map_zero]

end EtaleCohomology.Duality
