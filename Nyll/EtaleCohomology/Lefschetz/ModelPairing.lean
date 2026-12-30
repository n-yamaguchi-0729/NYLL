/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.PencilPairing
public import Nyll.EtaleCohomology.Lefschetz.GeometricPencil
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import Nyll.SchemeTheory.ProjectiveSpace.Pencils.AmbientStage
import Nyll.SchemeTheory.ProjectiveSpace.Pencils.OpenStage
import Nyll.SchemeTheory.ProjectiveSpace.Pencils.ClosedStage

/-!
# Descending the geometric boundary argument

The field of definition of the ambient variety, its marked member and the
graph complement may be chosen independently of the arithmetic model
used for monodromy. In particular the two Frobenius arguments need not
use the same power of Frobenius.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules Representation
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    {X Y V : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

variable (k : Type u) [Field k] [Finite k] [Algebra k K] [IsAlgClosure k K]
    (hℓ : IsUnit (ℓ : K)) (c : X ⟶ Spec (.of K)) [IsProper c]
    (m : ℕ) [SmoothOfRelativeDimension (m + 1) c]
    {M : X.Modules} (hM : IsInvertible M) (hA : @IsAmple X M hM.stacksLine)
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ c)]
    {Z : Set X} (F : SmoothPencil c j Z)
    (v : V ⟶ Y) (a : V ⟶ F.W) (ha : v ≫ F.e = a ≫ F.v)
    (haxis : LinearMap.ker (rationalEllAdicCohomologyPullback ℓ v m) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
    (B : BigEtaleSite.{u}) (hU : B.Contains F.U.toScheme) (hΩ : B.Contains (Spec (.of K)))
    (w : GeometricPoint (Spec (.of K)))

include k hA ha haxis

/-- Invariant cycles for the marked member of a smooth pencil over an
algebraic closure of a finite field. The invariant space is that of the
geometric fundamental group acting on the actual cohomology of the
member. The arithmetic models and the edge theorem are derived here. -/
theorem range_pullback_eq_pencil_invariants :
    let S : B.Scheme := ⟨F.U.toScheme, hU⟩
    letI : IsIntegral S.obj := F.integralBase
    letI := F.proper
    letI := F.smooth
    let τ := F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) =
      (familyMonodromy hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square m).invariants := by
  let S : B.Scheme := ⟨F.U.toScheme, hU⟩
  have : IsIntegral S.obj := F.integralBase
  have : IsAffine S.obj := F.affine
  have := F.proper
  have := F.smooth
  let τ := F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
  have : SmoothOfRelativeDimension 1 τ := F.smoothBase
  have : Smooth τ := SmoothOfRelativeDimension.smooth 1 τ
  have hdim : topologicalKrullDim S.obj ≤ (1 : ℕ) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 τ).le
  have he := range_fibre_eq_invariants hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square m hdim m
  have := F.open_ambient
  have := SmoothOfRelativeDimension.smooth m (j ≫ c)
  obtain ⟨k₀, hk₀, a₀, hf₀, hc₀, X₀, f₀, x₀, L₀, hL₀, hp₀, sx₀, hA₀⟩ :=
    SmoothPencil.exists_ample_finite_stage k c (m + 1) hM hA
  obtain ⟨k₁, hk₁, a₁, hf₁, hc₁, X₁, f₁, x₁, L₁, hL₁, U, hp₁, sx₁, hA₁, hU₁⟩ :=
    SmoothPencil.exists_open_finite_stage c f₀ x₀ sx₀ hL₀ hA₀ (F.v ≫ F.i)
  obtain ⟨l, hl, al, hfl, hcl, X₂, Y₂, Z₂, f, x, L, hL, g, y, j₀, i,
    hp, sx, hA', hg, hs, sy, hj, hi, hv⟩ :=
    SmoothPencil.exists_member_finite_stage c f₁ x₁ sx₁ hL₁ hA₁ U j
  exact range_pullback_eq_invariants_of_geometric_pencil hℓ c m j F v a ha haxis _ he
    x f sx hL hA' y g sy j₀ hj i (hU₁.trans hv)

/-- The only monodromy input needed for a pencil over the algebraic
closure of a finite field is injectivity on the dual fixed part. -/
theorem nondegenerate_restriction_of_dual_injectivity
    (hd : let S : B.Scheme := ⟨F.U.toScheme, hU⟩
          letI : IsIntegral S.obj := F.integralBase
          letI := F.proper
          letI := F.smooth
          let τ := F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K))
          let ρ := familyMonodromy hℓ B S hΩ F.b w τ F.π (j ≫ c) F.e F.square m
          Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual))
    (t : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (ht : Function.Injective t) :
    (LinearMap.BilinForm.restrict (tracePairing Y ℓ t (a := m) (b := m) (by omega)).flip
      (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))).Nondegenerate := by
  have hR := range_pullback_eq_pencil_invariants k hℓ c m hM hA j F v a ha haxis B hU hΩ w
  exact nondegenerate_pencil_invariants hℓ c m hM hA j F B hU hΩ w
    (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m)) hR hd t ht

end EtaleCohomology.Lefschetz
