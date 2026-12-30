/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.SmoothHyperplane
public import Nyll.SchemeTheory.ProjectiveSpace.FrobeniusPower
import Nyll.EtaleCohomology.Classical.AdicH0Naturality
import Nyll.EtaleCohomology.Classical.InvertiblePullback

/-!
# Frobenius and the top degree of a smooth proper scheme

The top Lefschetz power has already been proved without any input
from weights. Applying naturality to the powers of the Chern class
determines Frobenius on the target, without a normalization of the trace.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules Stacks.Frobenius
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}

/-- The eigenvalue on an extending ample class determines the action
on the entire top degree. -/
theorem pullback_top_of_eigenclass [ConnectedSpace Y] (n : ℕ)
    (η : rationalEllAdicCohomology ℓ Y 2)
    (ht : Function.Bijective (lefschetzMap η n n le_rfl)) (φ : Y ⟶ Y)
    (a : ℚ_[ℓ]) (he : rationalEllAdicCohomologyPullback ℓ φ 2 η = a • η)
    (z : rationalEllAdicCohomology ℓ Y (2 * n)) :
    rationalEllAdicCohomologyPullback ℓ φ (2 * n) z = a ^ n • z := by
  rw [bijective_lefschetzMap_iff, Nat.sub_self] at ht
  suffices ∀ z, rationalEllAdicCohomologyPullback ℓ φ (0 + 2 * n) z = a ^ n • z by
    rw [Nat.zero_add] at this
    exact this z
  intro z
  obtain ⟨x, rfl⟩ := ht.surjective z
  have hx : rationalEllAdicCohomologyPullback ℓ φ 0 x = x :=
    (rationalEllAdicH0LinearEquiv Y ℓ).injective
      (rationalEllAdicH0LinearEquiv_pullback ℓ φ x)
  rw [pullback_cupPower, he, hx, cupPower_smul]

variable {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral Y]
    (hℓ : IsUnit (ℓ : k)) (c : Y ⟶ Spec (.of k)) {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertible L) (g : Y ⟶ X) (φ : Y ⟶ Y) (hc : φ ≫ c = c)
    (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p) (r : ℕ)
    (hφ : φ ≫ g = g ≫ absoluteFrobeniusPow X p hX r)

include hc hφ in
/-- Geometric Frobenius scales the Chern class of a bundle defined
over the ground scheme by the cardinality of the base field. -/
theorem frobenius_pullback_cycleClass :
    rationalEllAdicCohomologyPullback ℓ φ 2
        (rationalInvertibleModuleCycleClass c ℓ hℓ (hL.pullback g)) =
      ((p ^ r : ℕ) : ℚ_[ℓ]) • rationalInvertibleModuleCycleClass c ℓ hℓ (hL.pullback g) := by
  obtain ⟨e⟩ := nonempty_pullback_iso_tensorPow_of_frobenius hL g φ p hX r hφ
  rw [rationalInvertibleModuleCycleClass_pullback, hc,
    rationalInvertibleModuleCycleClass_iso c ℓ hℓ _ ((hL.pullback g).tensorPow (p ^ r)) e,
    rationalInvertibleModuleCycleClass_tensorPow, Nat.cast_smul_eq_nsmul]

include hℓ hc hφ in
/-- Geometric Frobenius on the top cohomology of a geometrically
integral smooth proper scheme equipped with a descended ample bundle. -/
theorem frobenius_pullback_top (n : ℕ) [IsProper c] [SmoothOfRelativeDimension n c]
    (ha : @IsAmple Y _ (hL.pullback g).stacksLine)
    (z : rationalEllAdicCohomology ℓ Y (2 * n)) :
    rationalEllAdicCohomologyPullback ℓ φ (2 * n) z = ((p ^ r : ℕ) : ℚ_[ℓ]) ^ n • z :=
  pullback_top_of_eigenclass n _
    (bijective_lefschetzMap_top_of_isAmple hℓ n c (hL.pullback g) ha) φ _
    (frobenius_pullback_cycleClass hℓ c hL g φ hc p hX r hφ) z

end EtaleCohomology.Lefschetz
