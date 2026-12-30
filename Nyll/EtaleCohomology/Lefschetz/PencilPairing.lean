/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FamilyPairing
public import Nyll.EtaleCohomology.Lefschetz.GeometricPencil
import Nyll.EtaleCohomology.Lefschetz.TopRestriction
import Nyll.EtaleCohomology.Classical.InvertiblePullback
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-!
# Nondegeneracy on the invariant cycles of a pencil

The ample class on the ambient variety extends to the total space.
Its top power generates the top cohomology of the marked member.
The family pairing criterion therefore applies to the fixed subspace
of geometric monodromy over any algebraically closed field.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules Representation
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The middle intersection form restricts nondegenerately to a subspace
identified with the invariant cycles when the dual invariants inject into
the dual coinvariants. -/
theorem nondegenerate_pencil_invariants
    (hℓ : IsUnit (ℓ : K)) (c : X ⟶ Spec (.of K)) [IsProper c]
    (m : ℕ) {M : X.Modules} (hM : IsInvertible M) (hA : @IsAmple X M hM.stacksLine)
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ c)]
    {Z : Set X} (F : SmoothPencil c j Z)
    (B : BigEtaleSite.{u}) (hU : B.Contains F.U.toScheme) (hΩ : B.Contains (Spec (.of K)))
    (w : GeometricPoint (Spec (.of K))) :
    let S : B.Scheme := ⟨F.U.toScheme, hU⟩
    letI : IsIntegral S.obj := F.integralBase
    letI := F.proper
    letI := F.smooth
    let τ := F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
    ∀ R : Submodule ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y m),
    R = (familyMonodromy hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square m).invariants →
    (let ρ := familyMonodromy hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square m
     Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual)) →
    ∀ t : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective t →
      (LinearMap.BilinForm.restrict
        (tracePairing Y ℓ t (a := m) (b := m) (by omega)).flip R).Nondegenerate := by
  intro S τ R hR hd t ht
  let : IsIntegral S.obj := F.integralBase
  have : IsAffine S.obj := F.affine
  let := F.proper
  let := F.smooth
  have : SmoothOfRelativeDimension 1 τ := F.smoothBase
  have : Smooth τ := SmoothOfRelativeDimension.smooth 1 τ
  have hdim : topologicalKrullDim S.obj ≤ (1 : ℕ) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 τ).le
  have hs : Function.Surjective (rationalEllAdicCohomologyPullback ℓ F.e (2 * m)) := by
    refine surjective_top_of_factorization
      (rationalInvertibleModuleCycleClass c ℓ hℓ hM) m j F.e F.i F.member ?_
    rw [rationalInvertibleModuleCycleClass_pullback]
    exact bijective_lefschetzMap_top_of_isAmple hℓ m (j ≫ c) (hM.pullback j)
      (hM.isAmple_pullback_of_isClosedImmersion hA j)
  have hp := nondegenerate_family_invariants hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square
    hdim m hs t ht
  have he := hp hd
  rw [← hR] at he
  exact he

end EtaleCohomology.Lefschetz
