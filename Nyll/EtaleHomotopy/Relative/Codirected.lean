/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.FiberProduct
public import Mathlib.CategoryTheory.IsConnected

/-!
# Codirectedness before passage to homotopy classes

Proposition 1.2 of Friedlander, *Fibrations in étale homotopy theory*.
The category of relative hypercovers is connected and every cospan
admits a commuting square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} (x : T ⟶ X) (f : X ⟶ Y)

instance : CategoryTheory.IsConnected (RelativeHypercover x f) := by
  have : Nonempty (RelativeHypercover x f) := ⟨const x f⟩
  exact zigzag_isConnected fun U V => Zigzag.of_hom_inv U.toBase V.toBase

/-- Every cospan in the relative category can be completed to a square,
with special morphisms to both source objects. -/
theorem codirected {U V W : RelativeHypercover x f} (a : U ⟶ W) (b : V ⟶ W) :
    ∃ (R : RelativeHypercover x f) (p : R ⟶ U) (q : R ⟶ V), p ≫ a = q ≫ b :=
  ⟨fiberProduct a b, fiberFst a b, fiberSnd a b, fiberCondition a b⟩

end EtaleHomotopy.RelativeHypercover
