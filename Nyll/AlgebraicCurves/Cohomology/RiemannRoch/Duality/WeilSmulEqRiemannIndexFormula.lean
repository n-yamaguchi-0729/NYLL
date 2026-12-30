/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilDifferentialRankOne

/-! # From Weil differentials to the Riemann index formula -/

public section

namespace AlgebraicCurve

open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne

theorem weilDifferentialRankOne_of_riemannIndexFormula {K F : Type*}
    [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] [Nonempty (Place K F)]
    (formula : RiemannIndexFormula K F) : WeilDifferentialRankOne K F :=
  rankOne_of_index (γ := (genus K F : ℤ)) fun D => formula D

theorem exists_weilSmul_eq_of_riemannIndexFormula {K : Type*} {F : Type*}
  [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] [Nonempty (Place K F)]
    (hRI : RiemannIndexFormula K F)
    {φ μ : Module.Dual K (adeleSpace K F)} {W : Divisor K F}
    (hφ : φ ∈ omegaSpace W) (hμ : μ ∈ omegaSpace W) (hφ0 : φ ≠ 0) :
    ∃ f : F, μ = weilSmul K F f φ :=
  (weilDifferentialRankOne_of_riemannIndexFormula hRI
    (omegaSpace_le_weilDifferentialModule W hφ) hφ0
    (omegaSpace_le_weilDifferentialModule W hμ)).exists

end AlgebraicCurve
