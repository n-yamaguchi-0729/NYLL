/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.AmplePower
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

/-!
# Ample bundles on a hyperplane section

Transport ampleness across the tensor power comparison, and restrict
it to a closed subscheme using the scheme-module pullback.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {L : X.Modules}

/-- Ampleness of the positive powers for the natural tensor powers. -/
theorem IsInvertible.isAmple_of_iso_tensorPow (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) {d : ℕ} (hd : 0 < d)
    {M : X.Modules} (hM : IsInvertible M) (b : L.tensorPow d ≅ M) :
    @IsAmple X M hM.stacksLine := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let : Stacks.Ample.IsInvertibleModule X M := hM.stacksLine
  obtain ⟨e⟩ := nonempty_tensorPowModule_iso L d
  apply (Stacks.AmpleBridge.isAmple_iff_isAmple X _).mp
  apply (Stacks.RelativeVeryAmple.isAmple_congr _ _ (e ≪≫ b)).mp
  exact Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L d hd
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)

/-- Ampleness of the restriction, with no smoothness condition on the
closed subscheme. -/
theorem IsInvertible.isAmple_pullback_of_isClosedImmersion (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) (j : Y ⟶ X) [IsClosedImmersion j] :
    @IsAmple Y ((Modules.pullback j).obj L) (hL.pullback j).stacksLine := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let : Stacks.Ample.IsInvertibleModule Y ((Modules.pullback j).obj L) := (hL.pullback j).stacksLine
  apply (Stacks.AmpleBridge.isAmple_iff_isAmple Y _).mp
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion j L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)

end AlgebraicGeometry.Scheme.Modules
