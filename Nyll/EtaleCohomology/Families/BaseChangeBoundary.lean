/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapDeltaFunctor

/-!
# Boundary maps for a pulled-back short exact sequence

Use the square of connecting morphisms on the derived composites directly.
The source and target comparison formulas identify its horizontal maps with
the usual direct image boundaries.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace EtaleCohomology.Families

open Stacks.DerivedIndexing

attribute [local instance] HasDerivedCategory.standard

private theorem change_square {C : Type*} [Category* C] {A B D E : C}
    {f : A ⟶ B} {g g' : B ⟶ E} {a a' : A ⟶ D} {b : D ⟶ E}
    (hc : f ≫ g = a ≫ b) (hg : g = g') (ha : a = a') : f ≫ g' = a' ≫ b := by
  rw [← hg, ← ha, hc]

variable {X Y Z T : Scheme.{u}}

variable (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g)

/-- The base change comparison intertwines direct image boundaries
for the sequence pulled back over the square. -/
theorem edgeSquare_boundary
    {S : ShortComplex (Sheaf (smallEtaleTopology X) Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    (higherBaseChangeMapAb b g h e w n).app S.X₃ ≫
      (rightDerivedDeltaFunctorOfEnoughInjectives (smallEtalePushforwardAb h)).δ
        (hS.map_of_exact (smallEtalePullbackAb e)) n =
    (smallEtalePullbackAb b).map
        ((rightDerivedDeltaFunctorOfEnoughInjectives (smallEtalePushforwardAb g)).δ hS n) ≫
      (higherBaseChangeMapAb b g h e w (n + 1)).app S.X₁ := by
  have hs := change_square (higherBaseChangeMapAb_comm' b g h e w n hS)
    (higherBaseChangeδTarget_eq h e n hS) (higherBaseChangeδSource_eq b g n hS)
  exact hs

end EtaleCohomology.Families
