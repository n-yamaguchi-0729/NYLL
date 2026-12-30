/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction
import Nyll.AlgebraicCurves.Models.LocalGeometry.CoeMemSubAlgebraMapMemNonunitsRangeStalkEqIota0

/-! # Evaluation on the inverse chart of the glued model -/

public section

open CategoryTheory AlgebraicGeometry IntermediateField AlgebraicCurve

namespace AlgebraicCurve.CurveModel

universe u

theorem coe_mem_and_sub_algebraMap_mem_nonunits_of_range_stalk_eq_iotaInf
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
    [FiniteDimensional ↥K⟮t⟯ L]
    (P : closedPoints (glued K t) → Place K L)
    (hPst : ∀ x : closedPoints (glued K t),
      (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
          (algebraMap ((glued K t).presheaf.stalk x.val) (glued K t).functionField)).range =
        (P x).toValuationSubring.toSubring)
    (χ : ↥(chartRing K ({t⁻¹} : Set L)) →ₐ[K] K)
    (z : closedPoints (glued K t))
    (hz : z.val = (ιInf K t).base ((Spec.map (CommRingCat.ofHom χ.toRingHom)).base
      (IsLocalRing.closedPoint K))) :
    ∀ c : ↥(chartRing K ({t⁻¹} : Set L)),
      (c : L) ∈ (P z).toValuationSubring ∧
        (c : L) - algebraMap K L (χ c) ∈ (P z).toValuationSubring.nonunits := fun c =>
  chartValueAtCentre K t (chartRing K ({t⁻¹} : Set L)) (inclInf K t)
    (fun (a : ↥(chartRing K ({t⁻¹} : Set L))) =>
      coe_chartIncl K (singleton_inv_subset_pair t) a)
    (ιInf K t) (ιU_eq' K t).symm P hPst χ z hz c

end AlgebraicCurve.CurveModel
