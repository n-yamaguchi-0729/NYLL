/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.Valuation.LocalSubring

public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFiniteLocalizationAtPrimeQuasiFiniteAt
import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Nakayama

/-!
# Preparation in a local algebra over a henselian valuation ring

Compute the order of the element in the closed fibre by finite multiplicity.
In the quotient by the element, the first powers of the parameter generate
by Nakayama. Its next power has a relation with coefficients in the maximal
ideal, so the resulting monic polynomial reduces to a pure power. Use the
finite product criterion for absolute integral closedness to split it.
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing Polynomial

universe u

section Preparation

variable {R S : Type u} [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S]

private theorem small_coordinates {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤)
    {x : M} (h : x ∈ maximalIdeal R • (⊤ : Submodule R M)) :
    ∃ c : ι → R, (∀ i, c i ∈ maximalIdeal R) ∧ ∑ i, c i • v i = x := by
  classical
  rw [← hv] at h
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha y hy
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
    refine ⟨fun i ↦ a * b i, fun i ↦ Ideal.mul_mem_right _ _ ha, ?_⟩
    rw [← hb, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
  · rintro y z ⟨c, hc, he⟩ ⟨d, hd, hf⟩
    exact ⟨fun i ↦ c i + d i, fun i ↦ (maximalIdeal R).add_mem (hc i) (hd i), by
      simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩

private theorem finite_power_span [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] (z : S) (n : ℕ)
    (hn : z ^ n ∈ (maximalIdeal R).map (algebraMap R S))
    (hstep : ∀ x : S, ∃ a : R, ∃ y : S, x - (algebraMap R S a + z * y) ∈
      (maximalIdeal R).map (algebraMap R S)) :
    Submodule.span R (Set.range fun i : Fin n ↦ z ^ (i : ℕ)) = ⊤ := by
  let J := (maximalIdeal R).map (algebraMap R S)
  let N := Submodule.span R (Set.range fun i : Fin n ↦ z ^ (i : ℕ))
  let D := N ⊔ J.restrictScalars R
  have powers : ∀ x : S, z ^ 0 * x ∈ D := by
    refine Nat.decreasingInduction' (motive := fun i ↦ ∀ x : S, z ^ i * x ∈ D)
      (fun i hi _ ih ↦ ?_) (Nat.zero_le n) ?_
    · intro x
      obtain ⟨a, y, he⟩ := hstep x
      have ha : a • z ^ i ∈ N :=
        N.smul_mem a (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      have heq : z ^ i * x = a • z ^ i + z ^ (i + 1) * y +
          z ^ i * (x - (algebraMap R S a + z * y)) := by
        rw [Algebra.smul_def, pow_succ]
        ring
      rw [heq]
      exact D.add_mem (D.add_mem (Submodule.mem_sup_left ha) (ih y))
        (Submodule.mem_sup_right (J.mul_mem_left _ he))
    · exact fun x ↦ Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hn)
  have cover : (⊤ : Submodule R S) ≤ D := by
    intro x _
    simpa only [pow_zero, one_mul] using powers x
  have hf : Module.Finite R (S ⧸ J) := by
    let q := (Ideal.Quotient.mkₐ R J).toLinearMap
    have htop : N.map q = ⊤ := by
      refine _root_.eq_top_iff.mpr ?_
      intro b _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (cover (Submodule.mem_top (x := x)))
      refine ⟨y, hy, ?_⟩
      change Ideal.Quotient.mk J y = Ideal.Quotient.mk J x
      rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (show z ∈ J from hz), add_zero]
    have hg : N.FG := Submodule.fg_span (Set.finite_range _)
    exact ⟨htop ▸ hg.map q⟩
  have : Module.Finite R S := HenselianLocalRing.moduleFinite_of_finite_closedFibre hf
  apply _root_.eq_top_iff.mpr
  refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
  rw [Ideal.smul_top_eq_map]
  exact cover

private theorem parameter_relation [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] (h t : S) (hh : ¬ IsUnit h)
    (hres : Function.Surjective (algebraMap R (ResidueField S)))
    (ht : maximalIdeal S = Ideal.span {t} ⊔ (maximalIdeal R).map (algebraMap R S))
    (n : ℕ) (hn : t ^ n ∈ Ideal.span {h} ⊔ (maximalIdeal R).map (algebraMap R S)) :
    ∃ p : R[X], p.Monic ∧ p.map (residue R) = X ^ n ∧ h ∣ aeval t p ∧
      aeval t p - t ^ n ∈ (maximalIdeal R).map (algebraMap R S) := by
  let J : Ideal S := Ideal.span {h}
  let Q := S ⧸ J
  let q := Ideal.Quotient.mkₐ R J
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (fun htop ↦ hh (Ideal.span_singleton_eq_top.mp htop))
  have : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R Q) := by
    change IsLocalHom ((Ideal.Quotient.mk J).comp (algebraMap R S))
    infer_instance
  have : Algebra.EssFiniteType R Q :=
    Algebra.EssFiniteType.of_surjective q Ideal.Quotient.mk_surjective
  let I := (maximalIdeal R).map (algebraMap R S)
  let M := (maximalIdeal R).map (algebraMap R Q)
  have image {s : S} (hs : s ∈ I) : q s ∈ M := by
    have e : I.map (Ideal.Quotient.mk J) = M := by
      unfold I
      rw [Ideal.map_map]
      rfl
    exact e ▸ Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hs
  have hpow : q t ^ n ∈ M := by
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hn
    have hz : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [← map_pow, ← he, map_add, hz, zero_add]
    exact image hb
  have step (x : Q) : ∃ a : R, ∃ y : Q, x - (algebraMap R Q a + q t * y) ∈ M := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := hres (residue S s)
    have hs : s - algebraMap R S a ∈ maximalIdeal S := by
      rw [← residue_eq_zero_iff, map_sub, ← ha, IsScalarTower.algebraMap_apply R S (ResidueField S)]
      exact sub_self _
    rw [ht] at hs
    obtain ⟨w, hw, b, hb, he⟩ := Submodule.mem_sup.mp hs
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hw
    have heq : s - (algebraMap R S a + t * y) = b := by
      rw [sub_add_eq_sub_sub, ← he, add_sub_cancel_left]
    refine ⟨a, q y, ?_⟩
    have he' := congrArg q heq
    rw [map_sub, map_add, map_mul, q.commutes] at he'
    exact he'.symm ▸ image hb
  have hspan := finite_power_span (R := R) (q t) n hpow step
  have hs : q t ^ n ∈ maximalIdeal R • (⊤ : Submodule R Q) := by
    rw [Ideal.smul_top_eq_map]
    exact hpow
  obtain ⟨c, hc, he⟩ := small_coordinates _ hspan hs
  let f := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  refine ⟨X ^ n - f, monic_X_pow_sub (degree_sum_fin_lt c), ?_, ?_, ?_⟩
  · have hr (i : Fin n) := (residue_eq_zero_iff _).mpr (hc i)
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, hr, C_0, zero_mul, Finset.sum_const_zero, sub_zero]
  · apply Ideal.mem_span_singleton.mp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (aeval t (X ^ n - f)) = 0
    rw [← aeval_algHom_apply, map_sub, map_pow, aeval_X, sub_eq_zero]
    simpa only [f, map_sum, map_mul, map_pow, aeval_C, aeval_X, Algebra.smul_def] using he.symm
  · rw [map_sub, map_pow, aeval_X, sub_right_comm, sub_self, zero_sub]
    apply I.neg_mem
    unfold f
    rw [map_sum]
    refine I.sum_mem fun i _ ↦ ?_
    rw [map_mul, aeval_C]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc i))

end Preparation

/-- A parameter prepares elements that remain nonzero on the closed fibre. -/
theorem exists_eq_units_mul_prod_sub_algebraMap_of_notMem_map_maximalIdeal
    {L : Type u} [Field L] [IsAlgClosed L] (A : ValuationSubring L) [HenselianLocalRing ↥A]
    {S : Type u} [CommRing S] [IsLocalRing S] [Algebra ↥A S] [IsLocalHom (algebraMap ↥A S)]
    [Algebra.EssFiniteType ↥A S]
    (hres : Function.Surjective (algebraMap ↥A (ResidueField S)))
    (t : S) (ht : maximalIdeal S = Ideal.span {t} ⊔ (maximalIdeal ↥A).map (algebraMap ↥A S))
    (hprime : ((maximalIdeal ↥A).map (algebraMap ↥A S)).IsPrime)
    (h : S) (hh : h ∉ (maximalIdeal ↥A).map (algebraMap ↥A S)) :
    ∃ (n : ℕ) (u : Sˣ) (r : Fin n → ↥A), (∀ i, r i ∈ maximalIdeal ↥A) ∧
      h = (u : S) * ∏ i, (t - algebraMap ↥A S (r i)) := by
  classical
  let I := (maximalIdeal ↥A).map (algebraMap ↥A S)
  let B := S ⧸ I
  let q := Ideal.Quotient.mk I
  have : IsDomain B := Ideal.Quotient.isDomain I
  have : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have : IsLocalHom q := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing B := by
    have : IsNoetherianRing (↥A ⧸ maximalIdeal ↥A) :=
      inferInstanceAs (IsNoetherianRing (ResidueField A))
    exact Algebra.EssFiniteType.isNoetherianRing (↥A ⧸ maximalIdeal ↥A) (S ⧸ I)
  have hgen : maximalIdeal B = Ideal.span {q t} := by
    have hz : I.map q = ⊥ := by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
      ht, Ideal.map_sup, hz, sup_bot_eq, Ideal.map_span, Set.image_singleton]
  have ht' : ¬ IsUnit (q t) := (mem_maximalIdeal _).mp
    (hgen.symm ▸ Ideal.mem_span_singleton_self (q t))
  have hq : q h ≠ 0 := fun hz ↦ hh (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hmul : FiniteMultiplicity (q t) (q h) := FiniteMultiplicity.of_not_isUnit ht' hq
  obtain ⟨w, hw, hdiv⟩ := hmul.exists_eq_pow_mul_and_not_dvd
  let n := multiplicity (q t) (q h)
  have hu : IsUnit w := by
    by_contra hn
    have hm := (mem_maximalIdeal w).mpr hn
    rw [hgen, Ideal.mem_span_singleton] at hm
    exact hdiv hm
  have hn : t ^ n ∈ Ideal.span {h} ⊔ I := by
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑hu.unit⁻¹ : B)
    have hz : q (t ^ n - h * v) = 0 := by
      rw [map_sub, map_pow, map_mul, hw, show q v = _ from hv, mul_assoc,
        show _ * (↑hu.unit⁻¹ : B) = 1 from hu.mul_val_inv, mul_one]
      exact sub_self _
    exact Submodule.mem_sup.mpr ⟨h * v, Ideal.mem_span_singleton.mpr (dvd_mul_right h v),
      t ^ n - h * v, Ideal.Quotient.eq_zero_iff_mem.mp hz, by ring⟩
  by_cases unit : IsUnit h
  · refine ⟨0, unit.unit, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, unit.unit_spec]
  obtain ⟨p, hp, hred, ⟨c, hc⟩, hcong⟩ := parameter_relation h t unit hres ht n hn
  have hcunit : IsUnit c := by
    have he : q (aeval t p - t ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcong
    rw [hc, map_sub, map_pow, map_mul, sub_eq_zero] at he
    have hw' : q h = q t ^ n * w := hw
    have hcw : q c * w = 1 := mul_left_cancel₀ hq (by
      rw [← mul_assoc, he, ← hw', mul_one])
    exact isUnit_of_map_unit q c (isUnit_iff_exists_inv.mpr ⟨w, hcw⟩)
  have hclosed := (isAbsolutelyIntegrallyClosed_iff_isAlgClosed_fractionRing A L).mpr inferInstance
  obtain ⟨d, r, hr⟩ := (isAbsolutelyIntegrallyClosed_iff_fin_prod A).mp hclosed p hp
  refine ⟨d, hcunit.unit⁻¹, r, ?_, ?_⟩
  · intro i
    have hroot : p.IsRoot (r i) := dvd_iff_isRoot.mp (by
      rw [hr]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hzero := congrArg (residue A) (show p.eval (r i) = 0 from hroot)
    rw [← eval₂_at_apply, ← eval_map, hred, eval_pow, eval_X, map_zero] at hzero
    exact (residue_eq_zero_iff _).mp (not_not.mp fun hn ↦ pow_ne_zero n hn hzero)
  · have he : (∏ i, (t - algebraMap ↥A S (r i))) = h * c := by
      rw [← hc, hr, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [map_sub, aeval_X, aeval_C]
    rw [he, mul_left_comm, IsUnit.val_inv_mul, mul_one]

end ValuationSubring
