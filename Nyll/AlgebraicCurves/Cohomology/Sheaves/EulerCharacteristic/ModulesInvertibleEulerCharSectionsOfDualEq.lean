/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ModulesInvertibleEulerCharSectionsOfTensorEqAddSub
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

/-! # Euler number of the dual via the centered second difference -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

theorem eulerChar_sectionsOf_dual_eq
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (𝒱 : X.TwoAffineOpenCover) :
    ((Module.finrank K (𝒱.sectionsOf x (Scheme.Modules.tensorDual L)).H0 : ℤ)
        - Module.finrank K (𝒱.sectionsOf x (Scheme.Modules.tensorDual L)).H1)
      = 2 * ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0
        : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
                X.Modules)).H1)
        - ((Module.finrank K (𝒱.sectionsOf x L).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x L).H1)
          := by
  obtain ⟨hd, ⟨ev⟩⟩ := hL.dual
  have pair := β_ (Modules.tensorDual L) L ≪≫ ev
  have twice := 𝒱.eulerNumber_square_twist x hd hL
  have cancel := (α_ (Modules.tensorDual L) L L).symm ≪≫ whiskerRightIso pair L ≪≫ λ_ L
  rw [𝒱.eulerNumber_iso x cancel, 𝒱.eulerNumber_iso x pair] at twice
  change 𝒱.eulerNumber x (Modules.tensorDual L) =
    2 * 𝒱.eulerNumber x (𝟙_ X.Modules) - 𝒱.eulerNumber x L
  omega

end AlgebraicGeometry.Scheme.Modules.IsInvertible
