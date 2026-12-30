/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SerrePairingInt
public import Nyll.AlgebraicCurves.Cohomology.SerrePairing

public import Nyll.AlgebraicCurves.Cohomology.Cech.Residues.CoverSumResidueEqZeroResidueTheorem

/-! # Compatibility with the residue pairing on a curve -/

public section

universe u w

open AlgebraicCurve

namespace TwoChartCech.Cover

theorem serrePairingInt_eq_serrePairing
    {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar k F]
    [∀ v : AlgebraicCurve.Place k F, v.DCoordGenerates] [Nontrivial Ω[F⁄k]]
    [AlgebraicCurve.HasCanonicalDivisor (K := k) (F := F)] [AlgebraicCurve.HasPrincipalDivisors k F]
    (hRT : AlgebraicCurve.ResidueTheorem k F)
    {S₀ S₁ : Set (AlgebraicCurve.Place k F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (𝒰 : TwoChartCech.Cover.{u, u} k) {ι : Type w} [Fintype ι]
    (Λ : ι → 𝒰.LaurentChart) (hv : 𝒰.ResiduesVanishOnCoboundaries Λ)
    (ψ : 𝒰.A01 →ₐ[k] F)
    (hψ : ∀ s : 𝒰.A01, ψ s ∈ AlgebraicCurve.lSpaceOn (S₀ ∩ S₁) (0 : AlgebraicCurve.Divisor k F))
    (e1 : 𝒰.structureSheaf.H1 →ₗ[k] AlgebraicCurve.cechH1 S₀ S₁ (0 : AlgebraicCurve.Divisor k F))
    (he1 : ∀ s : 𝒰.A01, e1 (Submodule.Quotient.mk s) = Submodule.Quotient.mk ⟨ψ s, hψ s⟩)
    (eΩ : 𝒰.kaehler.H0 →ₗ[k] ↥(AlgebraicCurve.regularDifferentials k F))
    (p : ι ↪ AlgebraicCurve.Place k F) (hp : Set.range p = S₀ᶜ)
    (hres : ∀ (i : ι) (s : 𝒰.A01) (ω : 𝒰.kaehler.H0),
      (Λ i).residue (s • 𝒰.kaehler.r0 ω.val.1) =
        AlgebraicCurve.kaehlerResidueTerm ((eΩ ω : ↥(AlgebraicCurve.regularDifferentials k F)) :
          Ω[F⁄k])
          (AlgebraicCurve.diagonalHom k F (ψ s)) (p i))
    (ω : 𝒰.kaehler.H0) (x : 𝒰.structureSheaf.H1) :
    𝒰.serrePairingInt Λ hv ω x = AlgebraicCurve.serrePairing hRT hcover (eΩ ω) (e1 x) := by
  classical
  induction x using Submodule.Quotient.induction_on with
  | H s =>
    let f := fun v => kaehlerResidueTerm (eΩ ω : Ω[F⁄k]) (diagonalHom k F (ψ s)) v
    rw [he1, AlgebraicCurve.serrePairing_apply_mk_eq_finsum_ite, serrePairingInt_apply_mk]
    refine (Finset.sum_congr rfl (fun i _ => hres i s ω)).trans ((chart_sum p f).trans ?_)
    rw [hp]
    refine finsum_congr fun v => ?_
    by_cases mem : v ∈ S₀
    · exact (Set.indicator_of_notMem (show v ∉ S₀ᶜ from fun h => h mem) f).trans
        (ite_eq_left mem).symm
    · exact (Set.indicator_of_mem (show v ∈ S₀ᶜ from mem) f).trans (ite_eq_right mem).symm

end TwoChartCech.Cover
