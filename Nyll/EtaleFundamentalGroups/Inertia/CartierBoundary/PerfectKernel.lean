/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableQuotient
public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.PerfectKernel
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianizationPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverCondition
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableCriterion
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Perfect kernels and maximal prosolvable quotients across a boundary

The fundamental group of the complement maps to that of the ambient scheme with topologically
perfect kernel. Its maximal prosolvable quotient is invariant.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale
open ProCGroups.FiniteStepSolvableQuotients

open AlgebraicGeometry.CartierBoundary ProCGroups

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]

/-- 条件 `(†)` の下で、補集合は連結、包含が誘導する
基本群の準同型の核は位相的完全であり、その最大 prosolvable 商への誘導写像は同型である。 -/
theorem boundaryKernel_topologicallyPerfect_and_prosolvableEquiv
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hD : ConnectedCoverBoundaryCondition D) :
    ConnectedSpace D.1.supportComplement ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (point : Spec (CommRingCat.of Ω) ⟶ D.1.supportComplement),
        let f : π₁ᵉᵗ(point) →ₜ* π₁ᵉᵗ(point ≫ D.1.supportComplement.ι) :=
          fundamentalGroupHom D.1.supportComplement.ι point
        (commutator f.toMonoidHom.ker).topologicalClosure = ⊤ ∧
          ∃ e : ProsolvableQuotient π₁ᵉᵗ(point) ≃ₜ*
              ProsolvableQuotient π₁ᵉᵗ(point ≫ D.1.supportComplement.ι),
            ∀ g : π₁ᵉᵗ(point), e (QuotientGroup.mk g) = QuotientGroup.mk (f g) := by
  obtain ⟨hU, hboundary⟩ := fundamentalGroupHom_surjective_ker_eq_strictInertiaClosure D hD.1
  refine ⟨hU, ?_⟩
  let : ConnectedSpace D.1.supportComplement := hU
  intro Ω _ _ point
  let f : π₁ᵉᵗ(point) →ₜ* π₁ᵉᵗ(point ≫ D.1.supportComplement.ι) :=
    fundamentalGroupHom D.1.supportComplement.ι point
  have hf : Function.Surjective f := (hboundary Ω point).1
  have hAb : OpenNormalAbelianizationInjective f :=
    openNormalAbelianizationInjective_of_finiteDiscreteAbelianMapsKillKernel
      f hf (boundary_openNormalFiniteDiscreteAbelianMapsKillKernel D hhor hD point)
  refine ⟨kernel_topologicallyPerfect_of_openNormalAbelianizationInjective f hf hAb, ?_⟩
  refine ⟨prosolvableResidualQuotientContinuousMulEquiv f hf hAb, ?_⟩
  intro g
  rfl

end EtaleFundamentalGroups.CartierBoundary
