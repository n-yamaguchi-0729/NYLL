/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Nullstellensatz
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.PolynomialIrreducibility

import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Specializing an absolutely irreducible polynomial

The Stacks specialization theorem is formulated for points of an affine open.
Here the same condition on a field-valued point is expressed by a nonvanishing test.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.GeometricIrreducibilitySpecialization

open MvPolynomial

namespace P2mBertiniNoether

universe u v w

variable {σ : Type v}

theorem exists_C_mem_of_forall_exists_aeval_ne_zero
    {R : Type u} [CommRing R] [IsDomain R] {ι : Type v} [Finite ι]
    (J : Ideal (MvPolynomial ι R))
    (hJ : ∀ x : ι → AlgebraicClosure (FractionRing R), ∃ p ∈ J, aeval x p ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ C c ∈ J := by
  let K := FractionRing R
  let L := AlgebraicClosure K
  let S := (nonZeroDivisors R).map (C : R →+* MvPolynomial ι R)
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι K) := MvPolynomial.algebraMvPolynomial
  have : IsLocalization S (MvPolynomial ι K) := MvPolynomial.isLocalization _ _
  let I := J.map (algebraMap (MvPolynomial ι R) (MvPolynomial ι K))
  have empty : zeroLocus L I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨p, hp, nz⟩ := hJ x
    have mem : map (algebraMap R K) p ∈ I := Ideal.mem_map_of_mem _ hp
    have vanish := mem_zeroLocus_iff.mp hx _ mem
    rw [aeval_map_algebraMap] at vanish
    exact nz vanish
  have top : I = ⊤ := by
    apply Ideal.radical_eq_top.mp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L), empty, vanishingIdeal_empty]
  have meet : ¬ Disjoint (S : Set (MvPolynomial ι R)) (J : Set (MvPolynomial ι R)) :=
    fun disjoint => (IsLocalization.map_algebraMap_ne_top_iff_disjoint S
      (MvPolynomial ι K) J).mpr disjoint top
  obtain ⟨_, ⟨c, hc, rfl⟩, hit⟩ := Set.not_disjoint_iff.mp meet
  exact ⟨c, nonZeroDivisors.ne_zero hc, hit⟩

lemma exists_coeff_ne_zero_of_not_isUnit {E : Type w} [Field E] {p : MvPolynomial σ E}
    (hp0 : p ≠ 0) (hp : ¬ IsUnit p) : ∃ m : σ →₀ ℕ, m ≠ 0 ∧ p.coeff m ≠ 0 := by
  by_contra missing
  have constant : p = C (p.coeff 0) := by
    apply MvPolynomial.ext
    intro m
    by_cases hm : m = 0
    · rw [hm, coeff_zero_C]
    · rw [coeff_C_of_ne_zero hm]
      exact not_not.mp (fun ne => missing ⟨m, hm, ne⟩)
  have nonzero : p.coeff 0 ≠ 0 := fun h => hp0 (constant.trans ((congrArg C h).trans (map_zero C)))
  apply hp
  exact constant.symm ▸ (isUnit_iff_ne_zero.mpr nonzero).map C

lemma not_isUnit_of_coeff_ne_zero {E : Type w} [CommRing E] [IsReduced E] {p : MvPolynomial σ E}
    {m : σ →₀ ℕ} (hm : m ≠ 0) (h : p.coeff m ≠ 0) : ¬ IsUnit p := by
  refine fun invertible => h ?_
  obtain ⟨a, _, eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp invertible
  rw [eq, coeff_C_of_ne_zero hm]

variable {R : Type u} [CommRing R]

lemma bdd_of_dvd {E : Type w} [Field E] {φ : R →+* E} {F : MvPolynomial σ R}
    {g : MvPolynomial σ E} (hg : g ∣ map φ F) (hF : map φ F ≠ 0) :
    ∀ m ∈ g.support, ∀ s, m s ≤ F.totalDegree := by
  intro m hm s
  exact (monomial_le_degreeOf s hm).trans ((degreeOf_le_totalDegree g s).trans
    ((totalDegree_le_of_dvd_of_isDomain hg hF).trans (Finset.sup_mono (support_map_subset φ F))))

theorem bertiniNoether {R : Type u} [CommRing R] [IsDomain R] [Finite σ]
    (F : MvPolynomial σ R)
    (hF : Irreducible (map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (map φ F) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R))] at hF
  obtain ⟨c, hc, good⟩ := MvPolynomial.exists_away_irreducible_map.{u,u,u,v,w}
    R (FractionRing R) (AlgebraicClosure (FractionRing R)) σ F hF
  refine ⟨c, hc, fun E _ φ h => ?_⟩
  have unit : IsUnit (φ c) := isUnit_iff_ne_zero.mpr h
  have special := good E (IsLocalization.Away.lift c (g := φ) unit)
  rwa [IsLocalization.Away.lift_comp] at special

end P2mBertiniNoether

universe u v w

theorem
  _root_.MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure
    {R : Type u} [CommRing R] [IsDomain R] {σ : Type v} [Finite σ] (F : MvPolynomial σ R)
    (hF : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (MvPolynomial.map φ F) :=
  P2mBertiniNoether.bertiniNoether F hF
end AlgebraicCurves.Foundations.Polynomial.Proofs.GeometricIrreducibilitySpecialization
