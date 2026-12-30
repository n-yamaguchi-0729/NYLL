/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Nyll.SchemeTheory.RingTheory.Polynomial.MultisetLinearFactorNormalization

/-!
# Valuation Subring nat Degree map eq card roots of splits
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing Polynomial

/-- A scalar relating two integral polynomials is integral when the second polynomial
has monic reduction. A coefficient mapping to one supplies the unit used to recover it. -/
private theorem lift_scalar_of_monic_reduction
    {E k : Type*} [Field E] [Field k] (A : ValuationSubring E) (σ : A →+* k)
    (hσ : RingHom.ker σ = maximalIdeal A) {p q : A[X]} (hq : (q.map σ).Monic)
    {u : E} (hu : p.map (algebraMap A E) = C u * q.map (algebraMap A E)) :
    ∃ a : A, algebraMap A E a = u := by
  let d := (q.map σ).natDegree
  have hunit : IsUnit (q.coeff d) := by
    have hcoeff : σ (q.coeff d) = 1 := by
      rw [← coeff_map]
      exact hq
    by_contra h
    have hz : σ (q.coeff d) = 0 := by
      apply RingHom.mem_ker.mp
      rw [hσ, mem_maximalIdeal]
      exact h
    exact one_ne_zero (hcoeff.symm.trans hz)
  have hcoeff : algebraMap A E (p.coeff d) = u * algebraMap A E (q.coeff d) := by
    simpa only [coeff_map, coeff_C_mul] using congrArg (fun r : E[X] => r.coeff d) hu
  obtain ⟨w, hw⟩ := hunit
  refine ⟨p.coeff d * (↑(w⁻¹) : A), ?_⟩
  rw [map_mul, hcoeff, ← hw, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

/-- A split polynomial loses exactly its roots outside the valuation ring when reduced.
The factors at those roots are normalized to have constant reduction one. -/
theorem natDegree_map_eq_card_roots_of_splits
    {E k : Type*} [Field E] [Field k] (A : ValuationSubring E) (σ : A →+* k)
    (hσ : RingHom.ker σ = IsLocalRing.maximalIdeal A)
    (p : A[X]) (hp : p.map σ ≠ 0)
    (hsplit : Multiset.card (p.map (algebraMap A E)).roots = p.natDegree) :
    (p.map σ).natDegree = Multiset.card p.roots := by
  classical
  let roots := (p.map (algebraMap A E)).roots
  let inside := roots.filter (fun r => r ∈ A)
  let outside := roots.filter (fun r => r ∉ A)
  have hpartition : roots = inside + outside := (Multiset.filter_add_not _ _).symm
  have hin (r : E) (hr : r ∈ inside) : r ∈ A := (Multiset.mem_filter.mp hr).2
  have hout (r : E) (hr : r ∈ outside) : r ∉ A := (Multiset.mem_filter.mp hr).2
  have hout0 (r : E) (hr : r ∈ outside) : r ≠ 0 := by
    intro h
    subst r
    exact hout 0 hr A.zero_mem
  have hinv (r : E) (hr : r ∉ A) : r⁻¹ ∈ A.nonunits :=
    A.inv_mem_nonunits_iff.mpr (Or.inr hr)
  let inner := inside.pmap (fun r hr => (⟨r, hr⟩ : A)) hin
  let outer := outside.pmap (fun r hr => (⟨r⁻¹, A.nonunits_subset (hinv r hr)⟩ : A)) hout
  have hinner : inner.map (algebraMap A E) = inside := by
    dsimp only [inner]
    rw [Multiset.map_pmap]
    change inside.pmap (fun r _ => r) hin = inside
    rw [Multiset.pmap_eq_map, Multiset.map_id']
  have houter : outer.map (algebraMap A E) = outside.map (fun r => r⁻¹) := by
    dsimp only [outer]
    rw [Multiset.map_pmap]
    change outside.pmap (fun r _ => r⁻¹) hout = outside.map (fun r => r⁻¹)
    rw [Multiset.pmap_eq_map]
  have hσouter (a : A) (ha : a ∈ outer) : σ a = 0 := by
    dsimp only [outer] at ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_pmap.mp ha
    apply RingHom.mem_ker.mp
    rw [hσ]
    exact ValuationSubring.coe_mem_nonunits_iff.mp (hinv r (hout r hr))
  let f : A[X] := (inner.map fun a => X - C a).prod
  let g : A[X] := (outer.map fun a => 1 - C a * X).prod
  have hf : f.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hfm : f.map (algebraMap A E) = (inside.map fun r => (X - C r : E[X])).prod := by
    dsimp only [f]
    rw [Polynomial.map_multiset_prod, ← hinner, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
  have hgm : g.map (algebraMap A E) =
      ((outside.map fun r => r⁻¹).map fun r => (1 - C r * X : E[X])).prod := by
    dsimp only [g]
    rw [Polynomial.map_multiset_prod, ← houter, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
      map_X, map_C]
  have hgσ : g.map σ = 1 := by
    dsimp only [g]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
      map_X, map_C, hσouter a ha, C_0, zero_mul, sub_zero]
  let u := (p.map (algebraMap A E)).leadingCoeff * (outside.map fun r => -r).prod
  have hsplit' : C (p.map (algebraMap A E)).leadingCoeff *
      (roots.map fun r => X - C r).prod = p.map (algebraMap A E) :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C
      (hsplit.trans (natDegree_map_eq_of_injective (IsFractionRing.injective A E) p).symm)
  have hfacE : p.map (algebraMap A E) = C u * (f * g).map (algebraMap A E) := by
    rw [Polynomial.map_mul, hfm, hgm, ← hsplit', hpartition, Multiset.map_add, Multiset.prod_add,
      prod_X_sub_C_eq_C_mul_prod_one_sub outside hout0]
    dsimp only [u]
    rw [C_mul]
    ac_rfl
  have hfgσ : (f * g).map σ = f.map σ := by
    rw [Polynomial.map_mul, hgσ, mul_one]
  have hmonic : ((f * g).map σ).Monic := by
    rw [hfgσ]
    exact hf.map σ
  obtain ⟨a, ha⟩ := lift_scalar_of_monic_reduction A σ hσ hmonic hfacE
  have hfac : p = C a * (f * g) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective A E)
    simpa only [Polynomial.map_mul, map_C, ha] using hfacE
  have hfacσ : p.map σ = C (σ a) * f.map σ := by
    rw [hfac, Polynomial.map_mul, map_C, hfgσ]
  have haσ : σ a ≠ 0 := fun h => hp (by rw [hfacσ, h, C_0, zero_mul])
  have hg0 : g ≠ 0 := fun h => one_ne_zero (hgσ.symm.trans (by rw [h, Polynomial.map_zero]))
  have hgroots : g.roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have hgb : g.eval b = 0 := (mem_roots hg0).mp hb
    have h : (g.map σ).eval (σ b) = 0 := by rw [eval_map, eval₂_at_apply, hgb, map_zero]
    rw [hgσ, eval_one] at h
    exact one_ne_zero h
  have hprod0 : C a * (f * g) ≠ 0 := fun h => hp (by rw [hfac, h, Polynomial.map_zero])
  have hfg0 : f * g ≠ 0 := fun h => hprod0 (by rw [h, mul_zero])
  have hroots : p.roots = inner := by
    rw [hfac, roots_mul hprod0, roots_C, zero_add, roots_mul hfg0, hgroots, add_zero]
    exact roots_multiset_prod_X_sub_C inner
  rw [hfacσ, natDegree_C_mul haσ, hf.natDegree_map, hroots]
  exact natDegree_multiset_prod_X_sub_C_eq_card inner

end ValuationSubring
