/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.CupPower
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
import Nyll.EtaleCohomology.Classical.AdicH0Naturality

/-!
# Surjectivity of restriction in top degree

A hyperplane class extending to the ambient variety has all powers
extending to any intermediate family. Once its top power is bijective
on the fibre this gives surjectivity onto top cohomology without
choosing a trace or a trivialization of a Tate twist on the base.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X P Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (η : rationalEllAdicCohomology ℓ X 2) (m : ℕ) (j : Y ⟶ X)

/-- Top classes extend along a map carrying a Lefschetz class. -/
theorem surjective_top_of_bijective_lefschetzMap
    (ht : Function.Bijective
      (lefschetzMap (rationalEllAdicCohomologyPullback ℓ j 2 η) m m le_rfl)) :
    Function.Surjective (rationalEllAdicCohomologyPullback ℓ j (2 * m)) := by
  rw [bijective_lefschetzMap_iff, Nat.sub_self] at ht
  have hs : Function.Surjective (rationalEllAdicCohomologyPullback ℓ j (0 + 2 * m)) := by
    intro z
    obtain ⟨a, rfl⟩ := ht.surjective z
    obtain ⟨x, hx⟩ := (rationalEllAdicH0LinearEquiv X ℓ).surjective
      (rationalEllAdicH0LinearEquiv Y ℓ a)
    have he : rationalEllAdicCohomologyPullback ℓ j 0 x = a :=
      (rationalEllAdicH0LinearEquiv Y ℓ).injective
        ((rationalEllAdicH0LinearEquiv_pullback ℓ j x).trans hx)
    exact ⟨cupPower η 0 m x, (pullback_cupPower η 0 m j x).trans (congrArg _ he)⟩
  exact (congrArg (fun n => Function.Surjective (rationalEllAdicCohomologyPullback ℓ j n))
    (Nat.zero_add (2 * m))).mp hs

/-- When the restriction factors through a total space, the latter
already accounts for the entire top cohomology of the member. -/
theorem surjective_top_of_factorization (e : Y ⟶ P) (f : P ⟶ X) (he : e ≫ f = j)
    (ht : Function.Bijective
      (lefschetzMap (rationalEllAdicCohomologyPullback ℓ j 2 η) m m le_rfl)) :
    Function.Surjective (rationalEllAdicCohomologyPullback ℓ e (2 * m)) := by
  have hs := surjective_top_of_bijective_lefschetzMap η m j ht
  rw [← he, rationalEllAdicCohomologyPullback_comp] at hs
  intro z
  obtain ⟨a, ha⟩ := hs z
  exact ⟨rationalEllAdicCohomologyPullback ℓ f (2 * m) a, ha⟩

end EtaleCohomology.Lefschetz
