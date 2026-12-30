/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.SimpRw
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Places.Basic

public import Nyll.AlgebraicCurves.Cohomology.SerrePairing

/-! # Residues indexed by an embedding of places -/

public section

universe u w

open AlgebraicCurve

namespace TwoChartCech.Cover

/-- Sum over an embedded chart family by extending the summand by zero. -/
theorem chart_sum {ι : Type w} [Fintype ι] {V A : Type*} [AddCommMonoid A] (p : ι ↪ V)
    (f : V → A) :
    ∑ i, f (p i) = ∑ᶠ v, (Set.range p).indicator f v := by
  rw [← finsum_mem_def, finsum_mem_range (f := f) p.injective, finsum_eq_sum_of_fintype]

private theorem diagonal_residue_sum
    {k F : Type u} [Field k] [Field F] [Algebra k F] [HasCanonicalLocalResidueKStar k F]
    [∀ v : Place k F, v.DCoordGenerates] [Nontrivial Ω[F⁄k]]
    [HasCanonicalDivisor (K := k) (F := F)] [HasPrincipalDivisors k F]
    (h : ResidueTheorem k F) (ω : Ω[F⁄k]) (a : F) :
    ∑ᶠ v, kaehlerResidueTerm ω (diagonalHom k F a) v = 0 := by
  rcases eq_or_ne ω 0 with rfl | hω
  · exact finsum_eq_zero_of_forall_eq_zero (kaehlerResidueTerm_zero_left _)
  · simpa only [weilOfKaehler_apply] using h hω a

theorem sum_residue_eq_zero_of_residueTheorem
    {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar k F]
    [∀ v : AlgebraicCurve.Place k F, v.DCoordGenerates] [Nontrivial Ω[F⁄k]]
    [AlgebraicCurve.HasCanonicalDivisor (K := k) (F := F)] [AlgebraicCurve.HasPrincipalDivisors k F]
    (hRT : AlgebraicCurve.ResidueTheorem k F)
    (𝒰 : TwoChartCech.Cover.{u, u} k) {ι : Type w} [Fintype ι] (Λ : ι → 𝒰.LaurentChart)
    (Φ : Ω[𝒰.A01⁄k] →ₗ[k] Ω[F⁄k]) (p : ι ↪ AlgebraicCurve.Place k F)
    (hres : ∀ (i : ι) (η : Ω[𝒰.A01⁄k]),
      (Λ i).residue η = AlgebraicCurve.kaehlerResidueTerm (Φ η) (AlgebraicCurve.diagonalHom k F
        1) (p i))
    (η : Ω[𝒰.A01⁄k])
    (hreg : ∀ v : AlgebraicCurve.Place k F, v ∉ Set.range p →
      AlgebraicCurve.kaehlerResidueTerm (Φ η) (AlgebraicCurve.diagonalHom k F 1) v = 0) :
    ∑ i, (Λ i).residue η = 0 := by
  let term := fun v => kaehlerResidueTerm (Φ η) (diagonalHom k F 1) v
  refine (Finset.sum_congr rfl (fun i _ => hres i η)).trans ((chart_sum p term).trans ?_)
  exact (finsum_congr fun v => Set.indicator_apply_eq_self.mpr (hreg v)).trans
    (diagonal_residue_sum hRT (Φ η) 1)

end TwoChartCech.Cover
