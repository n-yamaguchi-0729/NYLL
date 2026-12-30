/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.ClosedFiniteness
public import Nyll.EtaleCohomology.Duality.FiniteBoundary
public import Nyll.EtaleCohomology.Duality.FiniteScalarAction
public import Nyll.EtaleCohomology.Duality.LevelTests
public import Nyll.EtaleCohomology.Lefschetz.InvariantEdge
import Nyll.EtaleCohomology.Classical.UniformReduction

/-!
# Rational extension across the boundary of a pencil

The product of the finite top cohomology groups is localized only after
evaluating on integral input classes. This preserves bounded torsion in
the comparison of levels without choosing a compatible family of traces.
The closed complement may be singular.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical EtaleCohomology.Duality
open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Z : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (U : X.Opens) (hu : (U : Set X).Nonempty)
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : Set.range U.ι.base = (Set.range i.base)ᶜ)

include hℓ p hu hi

/-- Extension from the smooth open is detected by testing against rational
classes of its closed complement. If an endomorphism acts on top cohomology
by a scalar, the same scalar governs the joint action on the tests. -/
theorem exists_rational_boundary_pairing :
    ∃ S : rationalEllAdicCohomology ℓ U m →ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ Z (m + 1) →ₗ[ℚ_[ℓ]]
        ℚ_[ℓ] ⊗[ℤ_[ℓ]] (∀ r, finiteLevelCohomology X ℓ r (2 * (m + 1))),
      (∀ x, x ∈ LinearMap.range (rationalEllAdicCohomologyPullback ℓ U.ι m) ↔
        ∀ y, S x y = 0) ∧
      ∀ (f : X ⟶ X) (g : U.toScheme ⟶ U.toScheme) (h : Z ⟶ Z),
        g ≫ U.ι = U.ι ≫ f → h ≫ i = i ≫ f → ∀ c : ℤ_[ℓ],
        (∀ x, rationalEllAdicCohomologyPullback ℓ f (2 * (m + 1)) x =
          algebraMap ℤ_[ℓ] ℚ_[ℓ] c • x) → ∀ x y,
        S (rationalEllAdicCohomologyPullback ℓ g m x)
          (rationalEllAdicCohomologyPullback ℓ h (m + 1) y) =
          algebraMap ℤ_[ℓ] ℚ_[ℓ] c • S x y := by
  have : ∀ r, Finite (finiteLevelCohomology X ℓ r m) :=
    fun r => finite_finiteLevelCohomology_of_proper ℓ p r m
  have hZ := finite_finiteLevelCohomology_of_proper ℓ (i ≫ p) 0 (m + 1)
  have : Module.Finite ℤ_[ℓ] (ellAdicCohomology Z ℓ (m + 1)) :=
    finite_ellAdicCohomology_of_mod Z ℓ (m + 1) hZ
  choose P hr he using exists_finite_boundary_pairing hℓ p m U hu i hi
  let π := ellAdicProjectionLinear U ℓ m
  let σ := ellAdicProjectionLinear Z ℓ (m + 1)
  refine ⟨extendPairing ℚ_[ℓ] (levelTests π σ P), ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_uniform_ellAdicProjection_multiple Z ℓ (m + 1) hZ
    let d : ℤ_[ℓ]⁰ := ⟨ℓ, mem_nonZeroDivisors_of_ne_zero
      (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)⟩
    refine mem_range_iff_levelTests_zero π σ P ℚ_[ℓ] (ellAdicCohomologyPullback ℓ U.ι m)
      (d ^ a) ?_ ?_
    · intro r y
      obtain ⟨b, hb⟩ := ha r y
      refine ⟨b, ?_⟩
      change ellAdicProjection Z ℓ (m + 1) r b = (ℓ : ℤ_[ℓ]) ^ a • y
      rw [hb, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    · intro x
      rw [mem_range_integral_pullback_iff]
      exact forall_congr' fun r => hr r (x.val r)
  · intro f g h hg hh c hc
    obtain ⟨d, hd⟩ := exists_uniform_scalar_multiple
      (finite_finiteLevelCohomology_of_proper ℓ p 0 (2 * (m + 1))) f c hc
    refine levelTests_equivariant π σ P ℚ_[ℓ] (ellAdicCohomologyPullback ℓ g m)
      (ellAdicCohomologyPullback ℓ h (m + 1)) c d ?_
    intro x y r
    exact (congrArg (fun z => d.val • z) (he r f g h hg hh (π r x) (σ r y))).trans (hd r _)

end EtaleCohomology.Lefschetz
