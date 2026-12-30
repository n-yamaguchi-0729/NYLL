/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.AmpleDivisor
public import Nyll.EtaleCohomology.Lefschetz.TopDegree
import Nyll.EtaleCohomology.Duality.TopTrace

/-!
# Hard Lefschetz for smooth proper integral curves

The degree of a nonempty effective representative detects the ample
class. Top cohomology admits an injection into the coefficient field,
so the resulting map out of degree zero is an isomorphism.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of K)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- Hard Lefschetz in both degrees on a smooth proper integral curve.
The line bundle need only be ample, with no chosen embedding or section. -/
theorem bijective_lefschetzMap_of_isAmple_curve {L : X.Modules}
    (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    ∀ i (hi : i ≤ 1),
      Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL) 1 i hi) := by
  obtain ⟨t, ht⟩ := Duality.exists_injective_top_trace hℓ p 1
  exact bijective_lefschetzMap_one_of_ne_zero _ t ht
    (rationalInvertibleModuleCycleClass_ne_zero_of_isAmple_curve p ℓ hℓ hL ha)

end EtaleCohomology.Lefschetz
