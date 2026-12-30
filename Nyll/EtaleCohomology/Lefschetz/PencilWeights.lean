/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.BoundaryWeights
public import Nyll.EtaleCohomology.Lefschetz.PencilRestriction

/-!
# Comparing the two images for a pencil over a finite field

Use the exact sequence with compact support for the complement of the
smooth part. The upper weight bound on the closed set, together with
purity on a smooth fibre, removes the boundary from the edge image.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical Stacks.EtaleCohomology

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U V P : Scheme.{u}}

/-- The invariant image on the smooth total space descends to the original
variety. Here `e ≫ π` includes the open subset of `X` away from the bad
members and the axis. The boundary group `B` tests extension by means of
a pairing valued in an arbitrary coefficient space `C`. -/
theorem range_pullback_eq_invariants_of_pencil_weights
    (j : Y ⟶ X) (ι : Y ⟶ P) (π : P ⟶ X) (hπ : ι ≫ π = j)
    (v : V ⟶ Y) (k : V ⟶ U) (e : U ⟶ P) (he : v ≫ ι = k ≫ e)
    (m : ℕ) {Γ : Type*} [Group Γ]
    (ρ : Representation ℚ_[ℓ] Γ (rationalEllAdicCohomology ℓ Y m))
    (hedge : LinearMap.range (rationalEllAdicCohomologyPullback ℓ ι m) = ρ.invariants)
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
    {B C : Type*} [AddCommGroup B] [Module ℚ_[ℓ] B]
    [AddCommGroup C] [Module ℚ_[ℓ] C] [FiniteDimensional ℚ_[ℓ] B]
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y m)]
    (S : rationalEllAdicCohomology ℓ U m →ₗ[ℚ_[ℓ]] B →ₗ[ℚ_[ℓ]] C)
    (ht : ∀ x, x ∈ LinearMap.range (rationalEllAdicCohomologyPullback ℓ (e ≫ π) m) ↔
      ∀ z, S x z = 0)
    {q : ℕ} (hq : 1 < q) {σ : ℚ_[ℓ] →+* ℂ}
    (F : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ U m))
    (G : Module.End ℚ_[ℓ] B)
    (h : ∀ x z, S (F x) (G z) = (q : ℚ_[ℓ]) ^ (m + 1) • S x z)
    (hG : IsCharpolyMixedOfWeightLE q σ ((m : ℤ) + 1) G)
    (H : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y m))
    (hH : IsCharpolyPureOfWeight q σ m H)
    (L : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ V m))
    (hv : ∀ y, rationalEllAdicCohomologyPullback ℓ v m (H y) =
      L (rationalEllAdicCohomologyPullback ℓ v m y))
    (hk : ∀ x, rationalEllAdicCohomologyPullback ℓ k m (F x) =
      L (rationalEllAdicCohomologyPullback ℓ k m x)) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants := by
  obtain ⟨p, r, hpr, hst, hp, hr⟩ := exists_coprime_boundary_polynomials hq m S
    (rationalEllAdicCohomologyPullback ℓ (e ≫ π) m) ht F G h hG H hH L
    (rationalEllAdicCohomologyPullback ℓ v m) (rationalEllAdicCohomologyPullback ℓ k m) hv hk
  have heq : rationalEllAdicCohomologyPullback ℓ (v ≫ j) m =
      (rationalEllAdicCohomologyPullback ℓ k m).comp
        (rationalEllAdicCohomologyPullback ℓ (e ≫ π) m) := by
    rw [← hπ, ← Category.assoc, he, Category.assoc]
    exact rationalEllAdicCohomologyPullback_comp _ _ _ _
  rw [← heq] at hst
  simp only [← heq] at hr
  exact range_pullback_eq_invariants_of_pencil j ι π hπ v k e he m ρ hedge
    _ p r hpr hst (fun y _ => hp y) hr haxis

end EtaleCohomology.Lefschetz
