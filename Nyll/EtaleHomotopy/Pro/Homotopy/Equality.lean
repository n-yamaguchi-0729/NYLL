/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Contraction
public import Nyll.EtaleHomotopy.Pro.Homotopy.Realization

/-!
# Simplicially homotopic maps in the homotopy category

The geometric realization of the cylinder projection is a homotopy
equivalence. The two face inclusions thus coincide in the localization.
This gives the homotopy invariance used by Friedlander,
*Étale Homotopy of Simplicial Schemes*, Proposition 4.5.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

/-- Projection from the simplicial cylinder is a weak equivalence. -/
theorem simplicialWeakEquivalence_cylinder (X : SSet.{u}) :
    simplicialWeakEquivalences (fst X Δ[1]) :=
  simplicialWeakEquivalence_of_deformation (SSet.ι₀_fst X) (cylinderContraction X)

/-- The two endpoints of the simplicial cylinder coincide in the homotopy category. -/
theorem simplicialHomotopyType_map_endpoints (X : SSet.{u}) :
    simplicialHomotopyType.map (SSet.ι₀ (X := X)) = simplicialHomotopyType.map SSet.ι₁ := by
  have := isIso_simplicialHomotopyType_map (simplicialWeakEquivalence_cylinder X)
  apply (cancel_mono (simplicialHomotopyType.map (fst X Δ[1]))).mp
  rw [← simplicialHomotopyType.map_comp, ← simplicialHomotopyType.map_comp,
    SSet.ι₀_fst, SSet.ι₁_fst]

/-- Simplicially homotopic maps represent the same map of homotopy types. -/
theorem simplicialHomotopyType_map_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    simplicialHomotopyType.map f = simplicialHomotopyType.map g := by
  conv_lhs => rw [← H.h₀, simplicialHomotopyType.map_comp]
  conv_rhs => rw [← H.h₁, simplicialHomotopyType.map_comp]
  rw [simplicialHomotopyType_map_endpoints]

end EtaleHomotopy
