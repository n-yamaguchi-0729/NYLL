/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LevelTransport

/-!
# From a compatible finite-level comparison to Frobenius pullback

For a given group element, it is enough to compare its action with
the pullbacks by an endomorphism separately on every finite quotient
of the coefficient ring.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open EtaleCohomology.Lefschetz
open scoped TensorProduct

namespace EtaleCohomology.Families

variable {ℓ : ℕ} [Fact ℓ.Prime] {T T' : Scheme.{u}} {i : ℕ}
    (q : ∀ r, finiteLevelCohomology T ℓ r i ≃+ finiteLevelCohomology T' ℓ r i)
    (hq : ∀ r z, q r (finiteLevelReduction T ℓ r i z) =
      finiteLevelReduction T' ℓ r i (q (r + 1) z))
    {G : Type*} [Group G]
    (ρ : ∀ r, Representation ℤ_[ℓ] G (finiteLevelCohomology T ℓ r i))
    (hρ : ∀ r g x, ρ r g (finiteLevelReduction T ℓ r i x) =
      finiteLevelReduction T ℓ r i (ρ (r + 1) g x))

/-- An element acting levelwise by a geometric pullback acts by the
corresponding pullback on rational cohomology. -/
theorem rationalFibreEquiv_pullback (g : G) (f : T' ⟶ T')
    (hg : ∀ r x, q r (ρ r g x) = finiteLevelCohomologyPullback ℓ f r i (q r x))
    (x : rationalEllAdicCohomology ℓ T i) :
    rationalFibreEquiv q hq (scalarExtension ℚ_[ℓ] (integralMonodromy ρ hρ) g x) =
      rationalEllAdicCohomologyPullback ℓ f i (rationalFibreEquiv q hq x) := by
  let L := (rationalFibreEquiv q hq).toLinearMap
  let u := scalarExtension ℚ_[ℓ] (integralMonodromy ρ hρ) g
  let v := rationalEllAdicCohomologyPullback ℓ f i
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact ((L.comp u).map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((v.comp L).map_add x y).symm)
  | tmul s x =>
    have ht : integralFibreEquiv q hq (integralMonodromy ρ hρ g x) =
        ellAdicCohomologyPullback ℓ f i (integralFibreEquiv q hq x) :=
      ellAdicCohomology_ext T' ℓ i fun r => hg r (x.val r)
    exact congrArg (fun y => s ⊗ₜ[ℤ_[ℓ]] y) ht

end EtaleCohomology.Families
