/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicCupPullback
public import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition
public import Nyll.EtaleCohomology.Lefschetz.InvariantCycles
public import Nyll.EtaleCohomology.Lefschetz.WeakPullback

/-!
# Restriction to a pencil fibre and removal of its axis

Let `P` be the total space of the smooth part of a pencil, and `Y` its fibre.
After removing the axis, the open fibre `V` maps into an open `U` of `X`
which maps back to `P`. We use the resulting commutative diagrams of schemes
to compare the two images in cohomology. The weight and localization inputs
are kept separate.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical Polynomial

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y D U V P : Scheme.{u}}

/-- In degree `a + 2`, the kernel supported on the axis already comes from `X`.
Here `d` includes the axis in the fibre, `v` includes its complement and `g`
is the Gysin map. Weak Lefschetz is used in degree `a` on both sections. -/
theorem ker_pullback_le_range_of_axis (j : Y ⟶ X) (d : D ⟶ Y) (v : V ⟶ Y)
    (η : rationalEllAdicCohomology ℓ X 2) (a : ℕ)
    (g : rationalEllAdicCohomology ℓ D a →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ Y (a + 2))
    (hex : Function.Exact g (rationalEllAdicCohomologyPullback ℓ v (a + 2)))
    (hj : ∀ n, Function.Bijective (finiteLevelCohomologyPullback ℓ j n a))
    (hd : ∀ n, Function.Bijective (finiteLevelCohomologyPullback ℓ d n a))
    (hclass : ∀ x, g (rationalEllAdicCohomologyPullback ℓ d a x) =
      rationalEllAdicCup Y ℓ a 2 (a + 2) rfl x (rationalEllAdicCohomologyPullback ℓ j 2 η)) :
    LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v (a + 2)) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (a + 2)) := by
  intro y hy
  obtain ⟨z, rfl⟩ := (hex y).mp hy
  obtain ⟨b, rfl⟩ := (bijective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ d a hd).2 z
  obtain ⟨x, rfl⟩ := (bijective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ j a hj).2 b
  exact ⟨rationalEllAdicCup X ℓ a 2 (a + 2) rfl x η,
    (rationalEllAdicCohomologyPullback_cup ℓ j a 2 (a + 2) rfl x η).trans (hclass _).symm⟩

/-- Transfer the invariant image from the total space of a smooth family to `X`.
Coprime annihilators on the open fibre separate the invariant classes from
the boundary. This requires no Frobenius-equivariant choice of lift to `P`. -/
theorem range_pullback_eq_invariants_of_pencil
    (j : Y ⟶ X) (ι : Y ⟶ P) (π : P ⟶ X) (hπ : ι ≫ π = j)
    (v : V ⟶ Y) (k : V ⟶ U) (e : U ⟶ P) (he : v ≫ ι = k ≫ e)
    (m : ℕ) {G : Type*} [Group G]
    (ρ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ Y m))
    (hedge : LinearMap.range (rationalEllAdicCohomologyPullback ℓ ι m) = ρ.invariants)
    (F : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ V m))
    (p q : Polynomial ℚ_[ℓ]) (hpq : IsCoprime p q)
    (hstable : LinearMap.range (rationalEllAdicCohomologyPullback ℓ (v ≫ j) m) ≤
      (LinearMap.range (rationalEllAdicCohomologyPullback ℓ (v ≫ j) m)).comap F)
    (hp : ∀ y ∈ ρ.invariants, aeval F p (rationalEllAdicCohomologyPullback ℓ v m y) = 0)
    (hq : ∀ x, aeval F q (rationalEllAdicCohomologyPullback ℓ k m x) ∈
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ (v ≫ j) m))
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m)) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants := by
  rw [rationalEllAdicCohomologyPullback_comp] at hstable
  simp only [rationalEllAdicCohomologyPullback_comp] at hq
  refine range_eq_invariants_of_coprime _ _ (rationalEllAdicCohomologyPullback ℓ k m)
    ρ F p q hpq ?_ ?_ hstable hp hq haxis
  · rw [← hedge, ← hπ, rationalEllAdicCohomologyPullback_comp]
    exact LinearMap.range_comp_le_range _ _
  · intro y hy
    rw [← hedge] at hy
    obtain ⟨z, rfl⟩ := hy
    refine ⟨rationalEllAdicCohomologyPullback ℓ e m z, ?_⟩
    have h := congrArg (fun f => rationalEllAdicCohomologyPullback ℓ f m) he
    simp only [rationalEllAdicCohomologyPullback_comp] at h
    exact LinearMap.congr_fun h.symm z

end EtaleCohomology.Lefschetz
