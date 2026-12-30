/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilSmulEqRiemannIndexFormula

/-! Expressing bounded Weil differentials as multiples of a Kähler differential. -/

public section

namespace AlgebraicCurve

/-- Moving a field multiplier across the residue pairing, coordinate by coordinate. -/
theorem weilOfKaehler_smul {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] [HasPrincipalDivisors K F]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]] [HasCanonicalLocalResidueKStar K F]
    {ω : Ω[F⁄K]} {f : F} (hω : ω ≠ 0) (hf : f ≠ 0) :
    weilOfKaehler K F (smul_ne_zero hf hω) = weilSmul K F f (weilOfKaehler K F hω) := by
  refine LinearMap.ext fun a => ?_
  rw [weilOfKaehler_apply, weilSmul_apply, weilOfKaehler_apply]
  exact finsum_congr fun v => kaehlerResidueTerm_smul_diagonal f ω (a.val v) v

theorem eq_zero_or_exists_eq_weilOfKaehler_smul_of_mem_omegaSpace
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] [Nonempty (Place K F)]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]] [HasCanonicalLocalResidueKStar K F]
    (hRI : RiemannIndexFormula K F) (hagree : WeilKaehlerAgree K F)
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (D : Divisor K F)
    (μ : Module.Dual K (adeleSpace K F)) (hμ : μ ∈ omegaSpace (K := K) (F := F) D) :
    μ = 0 ∨ ∃ (f : F) (hf : f ≠ 0), μ = weilOfKaehler K F (ω := f • ω₀) (smul_ne_zero hf hω₀) := by
  have rank : WeilDifferentialRankOne K F := weilDifferentialRankOne_of_riemannIndexFormula hRI
  obtain ⟨nz, bounded, _⟩ := hagree hω₀
  obtain ⟨f, eq, _⟩ := rank (omegaSpace_le_weilDifferentialModule _ bounded) nz
    (omegaSpace_le_weilDifferentialModule D hμ)
  rcases eq_or_ne f 0 with zero | notZero
  · rw [zero,
      AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne.weilSmul_zero_left]
      at eq
    exact .inl eq
  · exact .inr ⟨f, notZero, eq.trans (weilOfKaehler_smul hω₀ notZero).symm⟩

end AlgebraicCurve
