/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.BoundaryIntegralClosure
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.StandardExample
import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree

/-!
# Tame prime data of the actual boundary normalization

At every maximal prime of the literal integral closure in a boundary-root
fraction field, the actual prime residue-field extension has degree one
and is separable, and the Dedekind ramification index is the root exponent.
The index is invertible in the residue field of the contracted prime.

The local normalization calculation in `BoundaryIntegralClosure` uses
residue fields of local rings and the length-based ramification index.
Here it is connected to the prime residue fields, their canonical localized
coefficient map, and the ideal-power ramification index used by the
codimension-one ramification criteria. No comparison map or residue
separability is assumed. This supplies the prime-wise local conditions for
Stacks Project, Example 58.31.4 (tag `0EYF`); it does not assert the
unconstructed arbitrary-cover scheme predicate.
https://stacks.math.columbia.edu/tag/0EYF
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u

/-- The local-to-prime comparison is proved with abstract rings so that
residue-field localization never unfolds the boundary root construction. -/
private theorem localDvrPrimeData
    {R S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.IsTorsionFree R S]
    {n : ℕ} (hnUnit : IsUnit (n : R))
    (hindexS : (IsLocalRing.maximalIdeal S).ramificationIdx R = n)
    (hresidueS : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (Q : Ideal S) [Q.IsMaximal] :
    let : Algebra (Q.under R).ResidueField Q.ResidueField :=
      (Ideal.ResidueField.map (Q.under R) Q (algebraMap R S) rfl).toAlgebra
    Function.Bijective (algebraMap (Q.under R).ResidueField Q.ResidueField) ∧
      Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField ∧
      @Module.finrank (Q.under R).ResidueField Q.ResidueField _ _
        (Algebra.toModule (R := (Q.under R).ResidueField) (A := Q.ResidueField)) = 1 ∧
      sSup {k : ℕ | (Q.under R).map (algebraMap R S) ≤ Q ^ k} = n ∧
      IsUnit ((sSup {k : ℕ | (Q.under R).map (algebraMap R S) ≤ Q ^ k} : ℕ) :
        (Q.under R).ResidueField) := by
  intro hresidueAlgebra
  have hQeq : Q = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal inferInstance
  subst Q
  let q := IsLocalRing.maximalIdeal S
  have hbase : q.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.maximalIdeal_comap (algebraMap R S)
  have hbijective : Function.Bijective
      (algebraMap (q.under R).ResidueField q.ResidueField) := by
    refine ⟨(algebraMap (q.under R).ResidueField q.ResidueField).injective, ?_⟩
    intro z
    obtain ⟨b, rfl⟩ := q.algebraMap_residueField_surjective z
    obtain ⟨a₀, ha₀⟩ := hresidueS.surjective (IsLocalRing.residue S b)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a₀
    refine ⟨algebraMap R (q.under R).ResidueField a, ?_⟩
    change Ideal.ResidueField.map (q.under R) q (algebraMap R S) rfl
      (algebraMap R (q.under R).ResidueField a) = _
    rw [Ideal.ResidueField.map_algebraMap]
    exact congrArg (algebraMap (S ⧸ q) q.ResidueField) ha₀
  have hseparable : Algebra.IsSeparable (q.under R).ResidueField q.ResidueField := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hbijective.surjective x
    exact isSeparable_algebraMap a
  have hbaseNe : q.under R ≠ ⊥ := by
    rw [hbase]
    exact IsDiscreteValuationRing.not_a_field R
  have hmap := Ideal.map_ne_bot_of_ne_bot (S := S) hbaseNe
  have hindex : sSup {k : ℕ | (q.under R).map (algebraMap R S) ≤ q ^ k} = n := by
    rw [Ideal.sSup_pow_eq_multiplicity (IsLocalRing.maximalIdeal.isMaximal S).ne_top hmap,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (q.under R) q hmap]
    exact hindexS
  refine ⟨hbijective, hseparable, Module.finrank_of_bijective_algebraMap hbijective,
    hindex, ?_⟩
  rw [hindex]
  simpa only [map_natCast] using hnUnit.map (algebraMap R (q.under R).ResidueField)

/-- Every maximal prime of the literal normalization has trivial residue
extension and ramification index `n`, invertible in its base residue field.
The residue algebra is induced by the original coefficient map on the
actual prime localizations. -/
theorem standardKummerCover_boundaryTamePrimes
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (f : A) (hf : f ∈ nonZeroDivisors A)
    [IsReduced (A ⧸ Ideal.span ({f} : Set A))]
    (P : Ideal A) [P.IsPrime]
    (hP : P ∈ (Ideal.span ({f} : Set A)).minimalPrimes)
    {n : ℕ} (hn : 0 < n) (hnUnit : IsUnit (n : A)) :
    let V := Localization.AtPrime P
    let B := AdjoinRoot (X ^ n - C (algebraMap A V f))
    let hvaluation :=
      AlgebraicGeometry.isDiscreteValuationRing_of_mem_minimalPrimes hf inferInstance hP V
    let : IsDomain V := hvaluation.choose
    let : IsDiscreteValuationRing V := hvaluation.choose_spec.1
    ∃ hdomain : IsDomain B,
      let : IsDomain B := hdomain
      let : Module.FaithfullyFlat V B :=
        faithfullyFlat_adjoinRoot_X_pow_sub_C hn (algebraMap A V f)
      let N := integralClosure V (FractionRing B)
      ∀ (Q : Ideal N) [Q.IsMaximal],
        let : Algebra (Q.under V).ResidueField Q.ResidueField :=
          (Ideal.ResidueField.map (Q.under V) Q (algebraMap V N) rfl).toAlgebra
        Function.Bijective (algebraMap (Q.under V).ResidueField Q.ResidueField) ∧
          Algebra.IsSeparable (Q.under V).ResidueField Q.ResidueField ∧
          @Module.finrank (Q.under V).ResidueField Q.ResidueField _ _
            (Algebra.toModule (R := (Q.under V).ResidueField) (A := Q.ResidueField)) = 1 ∧
          sSup {k : ℕ | (Q.under V).map (algebraMap V N) ≤ Q ^ k} = n ∧
          IsUnit ((sSup {k : ℕ | (Q.under V).map (algebraMap V N) ≤ Q ^ k} : ℕ) :
            (Q.under V).ResidueField) := by
  intro V B hvaluation hdomainV hdvrV
  obtain ⟨hdomainB, hnormalization⟩ :=
    standardKummerCover_boundaryIntegralClosure f hf P hP hn hnUnit
  refine ⟨hdomainB, ?_⟩
  intro hdomainB' hflat N Q hQ
  obtain ⟨hdvrN, hlocalN, hindexN, hresidueN, _hunitN⟩ := hnormalization
  have hnUnitV : IsUnit (n : V) := by
    simpa only [map_natCast] using hnUnit.map (algebraMap A V)
  exact localDvrPrimeData (R := V) (S := N) hnUnitV hindexN hresidueN Q

end EtaleFundamentalGroups.Kummer
