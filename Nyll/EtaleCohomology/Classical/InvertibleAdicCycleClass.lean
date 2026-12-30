/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicKummerBoundary
public import Nyll.EtaleCohomology.Classical.CartierAdicCycleClass
public import Nyll.EtaleCohomology.Classical.InvertibleCartierComparison

/-!
# The first Chern class of an invertible module on an integral scheme

Compose the native line bundle class in H¹(Gₘ) with the adic Kummer boundary.
The comparison with the divisor line bundle fixes the sign, and the tensor
power formula allows passage to a very ample power even when ℓ divides the
exponent.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Scheme.Modules
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {L M : X.Modules}

/-- Rational first Chern class in geometric coordinates. -/
def rationalInvertibleModuleCycleClass (hL : IsInvertible L) :
    rationalEllAdicCohomology ℓ X 2 :=
  rationalKummerBoundary c ℓ hℓ (invertibleModuleMultiplicativeGroupH1 hL)

/-- The first Chern class depends only on the isomorphism class. -/
theorem rationalInvertibleModuleCycleClass_iso
    (hL : IsInvertible L) (hM : IsInvertible M) (e : L ≅ M) :
    rationalInvertibleModuleCycleClass c ℓ hℓ hL =
      rationalInvertibleModuleCycleClass c ℓ hℓ hM :=
  congrArg (rationalKummerBoundary c ℓ hℓ)
    (invertibleModuleMultiplicativeGroupH1_iso hL hM e)

/-- Tensor products of line bundles give sums of first Chern classes. -/
theorem rationalInvertibleModuleCycleClass_tensor (hL : IsInvertible L) (hM : IsInvertible M) :
    rationalInvertibleModuleCycleClass c ℓ hℓ (hL.tensor hM) =
      rationalInvertibleModuleCycleClass c ℓ hℓ hL +
        rationalInvertibleModuleCycleClass c ℓ hℓ hM := by
  unfold rationalInvertibleModuleCycleClass
  rw [invertibleModuleMultiplicativeGroupH1_tensor, map_add]

/-- Tensor powers give the corresponding integer multiples, including exponent zero. -/
theorem rationalInvertibleModuleCycleClass_tensorPow (hL : IsInvertible L) (d : ℕ) :
    rationalInvertibleModuleCycleClass c ℓ hℓ (hL.tensorPow d) =
      d • rationalInvertibleModuleCycleClass c ℓ hℓ hL := by
  unfold rationalInvertibleModuleCycleClass
  rw [invertibleModuleMultiplicativeGroupH1_tensorPow, map_nsmul]

/-- The first Chern class of `𝒪(D)` is the existing rational Cartier class of `D`. -/
theorem rationalInvertibleModuleCycleClass_invModule (D : Scheme.EffectiveCartierDivisor X) :
    rationalInvertibleModuleCycleClass c ℓ hℓ D.property.isInvertible.isInvertible_invModule =
      rationalEffectiveCartierCycleClass c ℓ hℓ D := by
  rw [rationalInvertibleModuleCycleClass, invertibleModuleMultiplicativeGroupH1_invModule]
  rfl

end EtaleCohomology
