/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.InvertibleAdicCycleClass
public import Nyll.EtaleCohomology.Lefschetz.CupPower

/-!
# Passing to a hyperplane divisor of a positive tensor power

The equivalence uses only rational coefficients. In particular the exponent
of the very ample power need not be prime to the coefficient prime.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {L : X.Modules} (hL : IsInvertible L)

/-- An effective Cartier divisor representing a positive power of the
line bundle gives an equivalent Lefschetz isomorphism in each degree. -/
theorem bijective_lefschetzMap_cartier_iff (D : Scheme.EffectiveCartierDivisor X)
    {d : ℕ} (hd : 0 < d) (e : L.tensorPow d ≅ D.val.invModule) (n i : ℕ) (hi : i ≤ n) :
    Function.Bijective (lefschetzMap (rationalEffectiveCartierCycleClass c ℓ hℓ D) n i hi) ↔
      Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass c ℓ hℓ hL) n i hi) := by
  rw [← rationalInvertibleModuleCycleClass_invModule,
    ← rationalInvertibleModuleCycleClass_iso c ℓ hℓ (hL.tensorPow d) _ e,
    rationalInvertibleModuleCycleClass_tensorPow]
  exact bijective_lefschetzMap_nsmul_iff _ n i hi d hd

end EtaleCohomology.Lefschetz
