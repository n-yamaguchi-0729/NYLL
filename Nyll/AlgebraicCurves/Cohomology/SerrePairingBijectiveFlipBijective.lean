/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.SerrePairing
public import Nyll.AlgebraicCurves.Cohomology.FiniteH1LinearEquivDualH1OmegaSpace
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.LinearEquivRegularDifferentialsOmegaSpaceZero
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1Bijective
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.GenusRiemannIndexCurve
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus

import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Perfection of Serre duality -/

public section

namespace AlgebraicCurve

theorem serreAdelicPairing_bijective {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]
    [HasCanonicalLocalResidueKStar K F]
    (hC : ConstantsAreBase K F) (hRT : ResidueTheorem K F) :
    Function.Bijective (serreAdelicPairing hRT) := by
  obtain ⟨dual, eval⟩ := dualH1_comparison (0 : Divisor K F)
  obtain ⟨forms, formula⟩ := exists_linearEquiv_regularDifferentials_omegaSpace_zero hC hRT
  have commute (ω : regularDifferentials K F) : dual (serreAdelicPairing hRT ω) = forms ω := by
    by_cases nz : ω.val ≠ 0
    · refine Subtype.ext (LinearMap.ext fun a => ?_)
      rw [formula ω nz, eval _ a (mem_adeleSpace_iff_mem_repartitions.mp a.property)]
      exact serreAdelicPairing_mk hRT ω nz
        ⟨a.val, mem_adeleSpace_iff_mem_repartitions.mp a.property⟩
    rw [show ω = 0 from Subtype.ext (not_ne_iff.mp nz), map_zero, map_zero, forms.map_zero]
  have same : ⇑(serreAdelicPairing hRT) = ⇑(forms.trans dual.symm) :=
    funext fun ω => dual.injective ((commute ω).trans (dual.apply_symm_apply _).symm)
  exact same.symm ▸ (forms.trans dual.symm).bijective

theorem serrePairing_bijective_and_flip_bijective {K : Type*} {F : Type*} [Field K] [Field F]
  [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]
    [HasCanonicalLocalResidueKStar K F]
    (hC : ConstantsAreBase K F) (hRT : ResidueTheorem K F)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁) :
    Function.Bijective (serrePairing hRT hcover) ∧
      Function.Bijective (serrePairing hRT hcover).flip := by
  obtain ⟨places, finite, γ, E, attained⟩ := stichtenothGenusExists_of_isCurveOver hC
  let cover := LinearEquiv.ofBijective (cechH1ToH1 hcover 0)
    (cechH1ToH1_bijective attained hcover h₀ h₁ 0)
  have := (finite_H1_and_exists_linearEquiv_dual_H1_omegaSpace hC 0).1
  have : Module.Finite K (cechH1 S₀ S₁ 0) := Module.Finite.equiv cover.symm
  have left : Function.Bijective (serrePairing hRT hcover) :=
    cover.dualMap.bijective.comp (serreAdelicPairing_bijective hC hRT)
  exact ⟨left, (LinearMap.IsPerfPair.of_bijective (serrePairing hRT hcover) left).bijective_right⟩

end AlgebraicCurve
