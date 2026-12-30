/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.BoundaryTests
public import Nyll.EtaleCohomology.Lefschetz.PencilWeights
import Nyll.EtaleCohomology.Lefschetz.DisjointCover

/-!
# Boundary tests on the graph of a pencil

Use the actual cohomology of the closed complement to test extension.
The endomorphisms in the tests are pullbacks. The required multiplier
comes from top cohomology of the original smooth proper variety.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical Stacks.EtaleCohomology

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y P V Z : Scheme.{u}}

private theorem pullback_intertwines (j : Y ⟶ X) (f : X ⟶ X) (g : Y ⟶ Y)
    (h : g ≫ j = j ≫ f) (m : ℕ) (x : rationalEllAdicCohomology ℓ X m) :
    rationalEllAdicCohomologyPullback ℓ j m (rationalEllAdicCohomologyPullback ℓ f m x) =
      rationalEllAdicCohomologyPullback ℓ g m (rationalEllAdicCohomologyPullback ℓ j m x) := by
  rw [← LinearMap.comp_apply, ← rationalEllAdicCohomologyPullback_comp,
    ← h, rationalEllAdicCohomologyPullback_comp, LinearMap.comp_apply]

private theorem rational_eq_zero_of_empty (h : V → False)
    {m : ℕ} (y : rationalEllAdicCohomology ℓ V m) : y = 0 := by
  let f := fun _ : PEmpty.{u+1} => 𝟙 V
  apply injective_rational_pullback_disjoint_cover (Y := fun _ => V) f
    (fun x => (h x).elim) (fun i => i.elim) ℓ m
  funext i
  exact i.elim

/-- The restriction image is the invariant part once the edge map for
the smooth family is known, the axis contributes only ambient classes,
and Frobenius has its expected weights on the fibre and the boundary. -/
theorem range_pullback_eq_invariants_of_boundary
    {K : Type u} [Field K] [IsAlgClosed K] (hℓ : IsUnit (ℓ : K)) [IsIntegral X]
    (p : X ⟶ Spec (.of K)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (j : Y ⟶ X) (ι : Y ⟶ P) (π : P ⟶ X) (hπ : ι ≫ π = j)
    (U : X.Opens) (e : U.toScheme ⟶ P) (he : e ≫ π = U.ι)
    (v : V ⟶ Y) (a : V ⟶ U.toScheme) (hv : v ≫ ι = a ≫ e)
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : Set.range U.ι.base = (Set.range i.base)ᶜ)
    {Γ : Type*} [Group Γ]
    (ρ : Representation ℚ_[ℓ] Γ (rationalEllAdicCohomology ℓ Y m))
    (hedge : LinearMap.range (rationalEllAdicCohomologyPullback ℓ ι m) = ρ.invariants)
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y m)]
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ Z (m + 1))]
    {q : ℕ} (hq : 1 < q) {σ : ℚ_[ℓ] →+* ℂ}
    (f : X ⟶ X) (g : U.toScheme ⟶ U.toScheme) (h : Z ⟶ Z)
    (r : Y ⟶ Y) (s : V ⟶ V)
    (hg : g ≫ U.ι = U.ι ≫ f) (hh : h ≫ i = i ≫ f)
    (hr : s ≫ v = v ≫ r) (hs : s ≫ a = a ≫ g)
    (hX : ∀ x, rationalEllAdicCohomologyPullback ℓ f (2 * (m + 1)) x =
      (q : ℚ_[ℓ]) ^ (m + 1) • x)
    (hY : IsCharpolyPureOfWeight q σ m (rationalEllAdicCohomologyPullback ℓ r m))
    (hZ : IsCharpolyMixedOfWeightLE q σ ((m : ℤ) + 1)
      (rationalEllAdicCohomologyPullback ℓ h (m + 1))) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants := by
  by_cases hu : (U : Set X).Nonempty
  · obtain ⟨S, ht, hS⟩ := exists_rational_boundary_pairing hℓ p m U hu i hi
    have hc : algebraMap ℤ_[ℓ] ℚ_[ℓ] ((q : ℤ_[ℓ]) ^ (m + 1)) = (q : ℚ_[ℓ]) ^ (m + 1) := by
      rw [map_pow, map_natCast]
    have hpair := hS f g h hg hh ((q : ℤ_[ℓ]) ^ (m + 1)) (by rw [hc]; exact hX)
    rw [hc] at hpair
    exact range_pullback_eq_invariants_of_pencil_weights j ι π hπ v a e hv m ρ hedge haxis
      S (by rw [he]; exact ht) hq (rationalEllAdicCohomologyPullback ℓ g m) _ hpair hZ _ hY
      (rationalEllAdicCohomologyPullback ℓ s m) (pullback_intertwines v r s hr m)
      (pullback_intertwines a g s hs m)
  · apply le_antisymm
    · rw [← hedge, ← hπ, rationalEllAdicCohomologyPullback_comp]
      exact LinearMap.range_comp_le_range _ _
    · intro y _
      apply haxis
      exact rational_eq_zero_of_empty (fun x => hu ⟨_, (a x).property⟩) _

end EtaleCohomology.Lefschetz
