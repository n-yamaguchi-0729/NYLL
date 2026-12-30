/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityInduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SmoothProperPoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBoundProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.RelativeCurveDualityReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.BoundaryDivisorDualityComponents
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LowerShriekLowDegreeInputProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LocalPurity

/-!
# Poincaré duality with prime field coefficients

Combine the geometric inputs of the induction over an algebraically
closed field. The top class of a point supplies an isomorphism and an
injective trace satisfies the good-trace condition. No choice of a trace
normalization is needed for vanishing and finiteness.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k))

include hℓ

/-- Poincaré duality on a dense open obtained from the relative curve step. -/
theorem poincareDualityCore : PoincareDualityCore ℓ k :=
  poincareDualityCore_of_inputs ℓ hℓ (cohomologicalDimensionInput_of_isAlgClosed ℓ k)
    (relativeCurveDualityInput_of_inputs ℓ k (boundaryDivisorDualityInput ℓ k)
      (properCurveRelativeDualityInput ℓ k))
    (lowerShriekLowDegreeInput ℓ k) (lisseDualityOfUnitInput ℓ k)

/-- Compactly supported duality on a smooth irreducible scheme, with the
ordinary factor initially written as Ext of extensions by zero. -/
theorem exists_perfectTrace_of_smooth (d : ℕ) {U : Scheme.{u}} (p : U ⟶ Spec (.of k))
    [SmoothOfRelativeDimension d p] [TopologicalSpace.NoetherianSpace U] [IrreducibleSpace U]
    (jc : CompactificationOf (Over.mk p)) (hdim : topologicalKrullDim jc.space ≤ d) :
    let O := unitSheaf (X := jc.space) ℓ
    let J := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
      (unitSheaf (X := U) ℓ)
    ∃ t : Ext.{u + 1} O J (2 * d) ≃+ ZMod ℓ,
      Ext.IsDualityPerfect O J (2 * d) t.toAddMonoidHom J ∧
        ∀ i, 2 * d < i → Subsingleton (Ext.{u + 1} J J i) := by
  have ht := topCohomologyPointClass ℓ k hℓ
  obtain ⟨t⟩ := (ht d U p jc).1
  have hg := isGoodTraceAux_of_injective hℓ ht d d U p jc t.toAddMonoidHom t.injective
  exact ⟨t, isDualityPerfect_unitSheaf_of_isGoodTrace ℓ (Purity.localPurity k ℓ hℓ)
    (poincareDualityCore hℓ) d p jc hdim t.toAddMonoidHom hg⟩

end EtaleCohomology.Duality
