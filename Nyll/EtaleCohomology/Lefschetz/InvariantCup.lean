/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RationalAdicCup
public import Nyll.EtaleCohomology.Lefschetz.InvariantEdge

/-!
# Passing equivariance of the right cup action to rational coefficients

The argument works degree by degree. The finite equivariance relation is
an equality at each level of the projective limit, and scalar extension
is computed on pure tensors.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open scoped TensorProduct

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {P Y : Scheme.{u}} {G : Type*} [Group G]
    (ρ : ∀ i r, Representation ℤ_[ℓ] G (finiteLevelCohomology Y ℓ r i))
    (hρ : ∀ i r g x, ρ i r g (finiteLevelReduction Y ℓ r i x) =
      finiteLevelReduction Y ℓ r i (ρ i (r + 1) g x))

private theorem scalarExtension_apply (i : ℕ) (g : G) (t : ℚ_[ℓ])
    (x : ellAdicCohomology Y ℓ i) :
    scalarExtension ℚ_[ℓ] (integralMonodromy (ρ i) (hρ i)) g (t ⊗ₜ[ℤ_[ℓ]] x) =
      t ⊗ₜ[ℤ_[ℓ]] integralMonodromy (ρ i) (hρ i) g x := rfl

variable (e : Y ⟶ P) {i j k : ℕ} (h : i + j = k)
    (hc : ∀ r g z x, ρ k r g (finiteLevelCup Y ℓ r i j k h z
      (finiteLevelCohomologyPullback ℓ e r j x)) =
      finiteLevelCup Y ℓ r i j k h (ρ i r g z) (finiteLevelCohomologyPullback ℓ e r j x))

include hc

/-- The action on the inverse limit commutes with right cup by a class
which extends to the total space. -/
theorem integralMonodromy_cup (g : G) (z : ellAdicCohomology Y ℓ i)
    (x : ellAdicCohomology P ℓ j) :
    integralMonodromy (ρ k) (hρ k) g (ellAdicCup Y ℓ i j k h z
      (ellAdicCohomologyPullback ℓ e j x)) =
    ellAdicCup Y ℓ i j k h (integralMonodromy (ρ i) (hρ i) g z)
      (ellAdicCohomologyPullback ℓ e j x) :=
  ellAdicCohomology_ext Y ℓ k fun r => hc r g (z.val r) (x.val r)

/-- Equivariance is preserved by localization even if the integral
cohomology groups contain torsion. -/
theorem rationalMonodromy_cup (g : G) (z : rationalEllAdicCohomology ℓ Y i)
    (x : rationalEllAdicCohomology ℓ P j) :
    scalarExtension ℚ_[ℓ] (integralMonodromy (ρ k) (hρ k)) g
        (rationalEllAdicCup Y ℓ i j k h z (rationalEllAdicCohomologyPullback ℓ e j x)) =
      rationalEllAdicCup Y ℓ i j k h
        (scalarExtension ℚ_[ℓ] (integralMonodromy (ρ i) (hρ i)) g z)
        (rationalEllAdicCohomologyPullback ℓ e j x) := by
  let D := rationalEllAdicCup Y ℓ i j k h
  let u := scalarExtension ℚ_[ℓ] (integralMonodromy (ρ i) (hρ i)) g
  let v := scalarExtension ℚ_[ℓ] (integralMonodromy (ρ k) (hρ k)) g
  let f := rationalEllAdicCohomologyPullback ℓ e j
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    exact ((v.comp (D.flip (f x))).map_add z w).trans
      ((congrArg₂ (· + ·) hz hw).trans (((D.flip (f x)).comp u).map_add z w).symm)
  | tmul s z =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      let a := s ⊗ₜ[ℤ_[ℓ]] z
      exact ((v.comp ((D a).comp f)).map_add x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (((D (u a)).comp f).map_add x y).symm)
    | tmul t x =>
      rw [rationalEllAdicCohomologyPullback_tmul, rationalEllAdicCup_tmul,
        scalarExtension_apply, scalarExtension_apply, rationalEllAdicCup_tmul,
        integralMonodromy_cup ρ hρ e h hc]

end EtaleCohomology.Lefschetz
