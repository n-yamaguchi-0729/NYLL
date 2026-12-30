/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.UnitExtLift
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
import Nyll.EtaleCohomology.Classical.ExtSupport
import Nyll.EtaleCohomology.Sites.CoefficientInverseImage

/-!
# Vanishing under pullback of a lifted self-extension

The small and large module inverse images are compared as left adjoints.
The coefficient comparison is an isomorphism on the constant unit.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology EtaleCohomology.Sites

namespace EtaleCohomology.Classical

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ]

/-- Vanishing of a self-extension after inverse image is preserved by
the comparison of coefficient universes. -/
theorem unitExtLift_inverseImage_eq_zero {n : ℕ}
    (x : Ext.{u} (liftedUnitSheaf X Λ) (liftedUnitSheaf X Λ) n)
    (hx : x.mapExactFunctor (etalePullback f (ULift.{u} Λ)) = (0 : Ext.{u} _ _ n)) :
    (unitExtLift X Λ n x).mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ f) =
      (0 : Ext.{u + 1} _ _ n) := by
  let P := moduleSheafLift X Λ
  let Q := moduleSheafLift Y Λ
  let F := etalePullback f (ULift.{u} Λ)
  let G := etaleModuleInverseImage.{u, 0} Λ f
  let h := etalePullbackPushforwardAdjunction f (ULift.{u} Λ)
  let h' := etaleModuleInverseImageAdj.{u, 0} Λ f
  let τ : P ⋙ G ⟶ F ⋙ Q :=
    coefficientInverseImageComparison (smallEtaleBaseChange f) (moduleUniverseLift.{u} Λ) h h'
  have : IsIso (τ.app (liftedUnitSheaf X Λ)) :=
    isIso_coefficientInverseImageComparison_constant (smallEtaleBaseChange f)
      (moduleUniverseLift.{u} Λ) h h' terminalIsTerminal
      (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ X.Etale))
      (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ))
  have hv := mapExactFunctor_zero_of_square.{u, u, u + 1, u + 1} F G P Q τ x hx
  let e := moduleSheafLiftUnitIso X Λ
  change (((Ext.mk₀ e.inv).comp (x.mapExactFunctor P) (zero_add n)).comp
    (Ext.mk₀ e.hom) (add_zero n)).mapExactFunctor G = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, hv, Ext.comp_zero, Ext.zero_comp]

end EtaleCohomology.Classical
