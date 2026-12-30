/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional

import StacksFrontier.RingTheory.Valuation.Extension.FundamentalInequality
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Total ramification from a coprime order

Distinct powers of a uniformizer give distinct orders modulo the ramification index.
The valuation sum lemma from the Stacks fundamental inequality then rules out a relation.
-/

public section

namespace AlgebraicCurve.Place

/-- An individual index is bounded by the field degree even for inseparable extensions. -/
theorem ramificationIndex_le_finrank_of_finite {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]
    (P : Place k L) : P.ramificationIndex F ≤ Module.finrank F L := by
  classical
  let e := P.ramificationIndex F
  obtain ⟨t, ht⟩ := P.exists_ord_eq_one
  have tn : t ≠ 0 := by
    intro h
    rw [h, P.ord_zero] at ht
    exact zero_ne_one ht
  have independent : LinearIndependent F (fun i : Fin e => t ^ i.val) := by
    rw [linearIndependent_iff']
    intro s a relation j hj
    by_contra hjn
    let S := s.filter (fun i => a i ≠ 0)
    let term (i : Fin e) := a i • t ^ i.val
    have nz (i : Fin e) (hi : i ∈ S) : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    have nonzero (i : Fin e) (hi : i ∈ S) : term i ≠ 0 :=
      smul_ne_zero (nz i hi) (pow_ne_zero _ tn)
    have digit (i : Fin e) (hi : i ∈ S) : P.ord (term i) % (e : ℤ) = i.val := by
      have ha : algebraMap F L (a i) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F L).injective).mpr (nz i hi)
      change P.ord (a i • t ^ i.val) % (e : ℤ) = _
      rw [Algebra.smul_def, P.ord_mul ha (pow_ne_zero _ tn), P.ord_restrict,
        ← zpow_natCast, P.ord_zpow, ht, mul_one]
      change ((e : ℤ) * (P.restrict F).ord (a i) + i.val) % (e : ℤ) = _
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast i.isLt)]
    have inj : Set.InjOn (fun i => P.adicValuation (term i)) ↑S := by
      intro i hi l hl eq
      change P.adicValuation (term i) = P.adicValuation (term l) at eq
      have same : P.ord (term i) = P.ord (term l) := by rw [Place.ord, Place.ord, eq]
      have indices := digit i hi
      rw [same, digit l hl] at indices
      exact Fin.ext (by omega)
    apply P.adicValuation.sum_ne_zero_of_injOn S term
      ⟨j, Finset.mem_filter.mpr ⟨hj, hjn⟩⟩ nonzero inj
    refine Eq.trans ?_ relation
    refine Finset.sum_filter_of_ne (s := s) (f := term) (p := fun i => a i ≠ 0)
      (fun i _ h => ?_)
    intro ha
    exact h (by simp only [term, ha, zero_smul])
  simpa only [Fintype.card_fin] using independent.fintype_card_le_finrank

theorem ramificationIndexAlong_eq_of_pow_eq_of_isCoprime_ord
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
      [AlgebraicCurve.HasPrincipalDivisors k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong k φ) (_hsep : AlgebraicCurve.SeparableAlong k φ)
    (n : ℕ) (hdeg : AlgebraicCurve.finrankAlong k φ = n)
    (c : F') (u : F) (hu : φ u = c ^ n)
    (P : AlgebraicCurve.Place k F')
    (hcop : IsCoprime ((P.restrictAlong φ hφ).ord u) (n : ℤ)) :
    P.ramificationIndexAlong φ = n := by
  have divides : (n : ℤ) ∣ (P.ramificationIndexAlong φ : ℤ) := by
    obtain ⟨a, b, bezout⟩ := hcop
    refine ⟨a * P.ord c + b * (P.ramificationIndexAlong φ : ℤ), ?_⟩
    have scale := P.ord_restrictAlong φ hφ u
    rw [hu, ← zpow_natCast, P.ord_zpow] at scale
    calc
      _ = (a * (P.restrictAlong φ hφ).ord u + b * n) * (P.ramificationIndexAlong φ : ℤ) := by
        rw [bezout, one_mul]
      _ = a * ((P.ramificationIndexAlong φ : ℤ) * (P.restrictAlong φ hφ).ord u) +
          b * n * (P.ramificationIndexAlong φ : ℤ) := by ring
      _ = _ := by rw [← scale]; ring
  apply Nat.le_antisymm
  · let : Algebra F F' := algebraAlong φ
    have : IsScalarTower k F F' := isScalarTower_along φ
    have : Module.Finite F F' := hfin
    exact (P.ramificationIndex_le_finrank_of_finite (F := F)).trans
      (show Module.finrank F F' = n from hdeg).le
  · exact Nat.le_of_dvd (P.one_le_ramificationIndexAlong φ hφ)
      (Int.natCast_dvd_natCast.mp divides)

end AlgebraicCurve.Place

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
