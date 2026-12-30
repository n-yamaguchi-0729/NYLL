/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
public import StacksFrontier.RingTheory.AdicCompletion.KerEval
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.RingTheory.AdicCompletion.Topology
import StacksFrontier.RingTheory.MvPowerSeries.PolynomialTruncation
import StacksFrontier.RingTheory.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing

/-!
# Adic completeness of a multivariate power series ring
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace MvPowerSeries_isAdicComplete_maximalIdeal

universe u v w

namespace M4cP4PS

open MvPowerSeries IsLocalRing Finsupp

variable {σ : Type u} {R : Type v} [CommRing R]

theorem smodEq_pow_smul_top_iff (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [← Ideal.one_eq_top, smul_eq_mul, mul_one]
  exact SModEq.sub_mem

theorem maximalIdeal_eq_comap [IsLocalRing R] :
    maximalIdeal (MvPowerSeries σ R) =
      (maximalIdeal R).comap (constantCoeff (σ := σ) (R := R)) := by
  let f := constantCoeff (σ := σ) (R := R)
  have hf : Function.Surjective f := fun a ↦ ⟨C a, constantCoeff_C a⟩
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  exact (IsLocalRing.maximalIdeal_comap f).symm

theorem mem_pow_span_X_of_coeff_eq_zero [Finite σ] (k : ℕ) (φ : MvPowerSeries σ R)
    (hφ : ∀ m : σ →₀ ℕ, m.degree < k → coeff m φ = 0) :
    φ ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k := by
  let e := Finite.equivFin σ
  let ρ := MvPowerSeries.renameEquiv R e
  have hφ' (d : Fin (Nat.card σ) →₀ ℕ) (hd : (∑ i, d i) < k) : coeff d (ρ φ) = 0 := by
    have hdeg : (d.embDomain e.symm.toEmbedding).degree < k := by
      rwa [embDomain_eq_mapDomain, degree_mapDomain, degree_eq_sum]
    have hcoeff := MvPowerSeries.coeff_embDomain_rename e.symm.toEmbedding (ρ φ) d
    change coeff (d.embDomain e.symm.toEmbedding) (ρ.symm (ρ φ)) = coeff d (ρ φ) at hcoeff
    rw [AlgEquiv.symm_apply_apply] at hcoeff
    exact hcoeff.symm.trans (hφ _ hdeg)
  have hX : Ideal.map ρ.toRingHom (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) =
      Ideal.span (Set.range (X : Fin (Nat.card σ) → MvPowerSeries (Fin (Nat.card σ)) R)) := by
    have hcomp : ρ.toRingHom ∘ (X : σ → MvPowerSeries σ R) =
        (X : Fin (Nat.card σ) → MvPowerSeries (Fin (Nat.card σ)) R) ∘ e := by
      funext i
      exact MvPowerSeries.rename_X e i
    rw [Ideal.map_span, ← Set.range_comp, hcomp, e.surjective.range_comp]
  have hmem := Stacks.MvPowerSeries.RegularParameters.mem_pow_span_range_X_iff.mpr hφ'
  rw [← hX, ← Ideal.map_pow] at hmem
  obtain ⟨ψ, hψ, hEq⟩ := (Ideal.mem_map_iff_of_surjective ρ.toRingHom ρ.surjective).mp hmem
  exact ρ.injective hEq ▸ hψ

theorem sub_truncTotal_mem_pow_span_X [Finite σ] (k : ℕ) (φ : MvPowerSeries σ R) :
    φ - (truncTotal k φ : MvPolynomial σ R) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^
      k := by
  refine mem_pow_span_X_of_coeff_eq_zero k _ fun m hm => ?_
  rw [map_sub, sub_eq_zero, MvPolynomial.coeff_coe]
  exact (coeff_truncTotal φ hm).symm

section LocalCoeff

variable [IsLocalRing R]

local notation "𝔐" => maximalIdeal (MvPowerSeries σ R)
local notation "𝔪" => maximalIdeal R

theorem coeff_mem_pow_of_mem_pow (n : ℕ) (x : MvPowerSeries σ R) (hx : x ∈ 𝔐 ^ n) (m : σ →₀ ℕ) :
    coeff m x ∈ 𝔪 ^ (n - m.degree) := by
  classical
  -- Only variables in the support of the selected monomial affect its coefficient.
  let index := Fintype.equivFin ↥m.support
  let e := index.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : (m.support : Set σ) ⊆ Set.range e := by
    intro i hi
    refine ⟨index ⟨i, hi⟩, ?_⟩
    change ((index.symm (index ⟨i, hi⟩) : ↥m.support) : σ) = i
    rw [Equiv.symm_apply_apply]
  let d := m.comapDomain e e.injective.injOn
  have hd : d.embDomain e = m := embDomain_comapDomain he
  have hdeg : d.degree = m.degree := by
    calc
      d.degree = (d.embDomain e).degree := by rw [embDomain_eq_mapDomain, degree_mapDomain]
      _ = m.degree := congrArg Finsupp.degree hd
  let f := (killCompl (R := R) e).toRingHom
  have hf : Function.Surjective f := fun y ↦ ⟨rename e y, killCompl_rename_app (e := e) y⟩
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hmap : (𝔐 ^ n).map f = maximalIdeal _ ^ n := by
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective f hf]
  let I := Ideal.map (C (σ := Fin (Fintype.card ↥m.support))) 𝔪
  let J := Ideal.span (Set.range (X (R := R) (σ := Fin (Fintype.card ↥m.support))))
  have hmax : maximalIdeal (MvPowerSeries (Fin (Fintype.card ↥m.support)) R) = I ⊔ J :=
    Stacks.CompleteLocalRing.RegularSubring.maximalIdeal_mvPowerSeries R _
  have hsplit : (I ⊔ J) ^ n ≤ I ^ (n - d.degree) ⊔ J ^ (d.degree + 1) := by
    rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
    apply Finset.sup_le
    intro i hi
    by_cases h : n - d.degree ≤ i
    · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
        ((Ideal.pow_le_pow_right h).trans le_sup_left))
    · refine Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
        ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
      omega
  have hfx : f x ∈ (I ⊔ J) ^ n := by
    rw [← hmax, ← hmap]
    exact Ideal.mem_map_of_mem f hx
  obtain ⟨g, hg, h, hh, heq⟩ := Submodule.mem_sup.mp (hsplit hfx)
  have hg' : coeff d g ∈ 𝔪 ^ (n - d.degree) := by
    change g ∈ (Ideal.map C 𝔪) ^ (n - d.degree) at hg
    rw [← Ideal.map_pow] at hg
    exact MvPowerSeries.coeff_mem_of_mem_map_C hg d
  have hh' : coeff d h = 0 :=
    Stacks.MvPowerSeries.RegularParameters.coeff_eq_zero_of_mem_pow_span_range_X hh d
      (by rw [← degree_eq_sum]; exact Nat.lt_succ_self _)
  have hcoeff : coeff d (f x) ∈ 𝔪 ^ (n - d.degree) := by
    simpa only [← heq, map_add, hh', add_zero] using hg'
  change coeff d (killCompl e x) ∈ 𝔪 ^ (n - d.degree) at hcoeff
  rwa [coeff_killCompl, hd, hdeg] at hcoeff

theorem C_mem_pow (k : ℕ) (c : R) (hc : c ∈ 𝔪 ^ k) : (C c : MvPowerSeries σ R) ∈ 𝔐 ^ k := by
  let f := C (σ := σ) (R := R)
  have h : Ideal.map f 𝔪 ≤ 𝔐 := by
    rw [maximalIdeal_eq_comap, Ideal.map_le_iff_le_comap, Ideal.comap_comap, constantCoeff_comp_C,
      Ideal.comap_id]
  have hc' : f c ∈ (Ideal.map f 𝔪) ^ k := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hc
  exact Ideal.pow_right_mono h k hc'

theorem span_X_le : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤ 𝔐 :=
  Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    change X i ∈ 𝔐
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero)

variable [Finite σ]

theorem monomial_one_mem_pow (m : σ →₀ ℕ) :
    (monomial m (1 : R) : MvPowerSeries σ R) ∈ 𝔐 ^ m.degree := by
  let : Fintype σ := Fintype.ofFinite σ
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_pow (span_X_le (Ideal.subset_span (Set.mem_range_self i))) _

theorem monomial_mem_pow (n : ℕ) (m : σ →₀ ℕ) (c : R) (hc : c ∈ 𝔪 ^ (n - m.degree)) :
    (monomial m c : MvPowerSeries σ R) ∈ 𝔐 ^ n := by
  rw [monomial_eq', ← monomial_one_eq]
  refine Ideal.pow_le_pow_right (show n ≤ n - m.degree + m.degree by omega) ?_
  rw [pow_add]
  exact Ideal.mul_mem_mul (C_mem_pow _ c hc) (monomial_one_mem_pow (R := R) m)

theorem mem_pow_of_coeff_mem_pow (n : ℕ) (x : MvPowerSeries σ R)
    (hx : ∀ m : σ →₀ ℕ, m.degree < n → coeff m x ∈ 𝔪 ^ (n - m.degree)) : x ∈ 𝔐 ^ n := by
  classical
  let p := truncTotal n x
  have hp : (p : MvPowerSeries σ R) ∈ 𝔐 ^ n := by
    change MvPolynomial.coeToMvPowerSeries.ringHom p ∈ _
    rw [p.as_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : m.degree < n := lt_of_not_ge fun h =>
      (MvPolynomial.mem_support_iff.mp hm) (coeff_truncTotal_eq_zero x h)
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    exact monomial_mem_pow n m _ ((coeff_truncTotal x hdeg).symm ▸ hx m hdeg)
  have hd := Ideal.pow_right_mono span_X_le n (sub_truncTotal_mem_pow_span_X n x)
  exact sub_add_cancel x (p : MvPowerSeries σ R) ▸ Ideal.add_mem _ hd hp

open scoped Topology MvPowerSeries.WithPiTopology in
theorem isAdicComplete_maximalIdeal [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete 𝔐 (MvPowerSeries σ R) := by
  let : WithIdeal R := ⟨𝔪⟩
  have hR : IsAdic 𝔪 := rfl
  have hComplete := hR.isAdicComplete_iff.mp (inferInstance : IsAdicComplete 𝔪 R)
  have : CompleteSpace R := hComplete.1
  have : T2Space R := hComplete.2
  have hS : IsAdic 𝔐 := by
    refine isAdic_iff.mpr ⟨?_, ?_⟩
    · intro n
      let U : Set ((σ →₀ ℕ) → R) := ((𝔐 ^ n : Ideal _) : Set (MvPowerSeries σ R))
      change IsOpen U
      have hEq : U =
          {m : σ →₀ ℕ | m.degree < n}.pi (fun m ↦ ((𝔪 ^ (n - m.degree) : Ideal R) : Set R)) := by
        ext x
        exact ⟨fun hx m _ ↦ coeff_mem_pow_of_mem_pow n x hx m, mem_pow_of_coeff_mem_pow n x⟩
      rw [hEq]
      exact isOpen_set_pi (finite_of_degree_lt (σ := σ) n)
        (fun m _ ↦ (Ideal.openAddSubgroup 𝔪 (n - m.degree)).isOpen')
    · intro s hs
      let U : Set ((σ →₀ ℕ) → R) := s
      have hU : U ∈ 𝓝 (fun _ : σ →₀ ℕ ↦ (0 : R)) := hs
      rw [nhds_pi] at hU
      obtain ⟨⟨D, k⟩, ⟨hD, -⟩, hsub⟩ := hR.hasBasis_nhds_zero.pi_self.mem_iff.mp hU
      classical
      let d := hD.toFinset.sup Finsupp.degree
      refine ⟨k + d, fun x hx ↦ hsub ?_⟩
      intro m hm
      have hdeg : m.degree ≤ d := Finset.le_sup (hD.mem_toFinset.mpr hm)
      exact Ideal.pow_le_pow_right (by omega) (coeff_mem_pow_of_mem_pow (k + d) x hx m)
  exact hS.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end LocalCoeff

end M4cP4PS

/-- Completeness in finitely many variables over a complete local ring. -/
theorem _root_.MvPowerSeries.isAdicComplete_maximalIdeal_of_finite
    {σ : Type u} {R : Type v} [Finite σ] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries σ R)) (MvPowerSeries σ R) :=
  M4cP4PS.isAdicComplete_maximalIdeal
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.MvPowerSeries_isAdicComplete_maximalIdeal
end ProofImplementation
