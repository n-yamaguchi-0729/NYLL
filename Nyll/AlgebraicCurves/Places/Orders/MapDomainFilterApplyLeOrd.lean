/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
# Specialization of a nonnegative divisor on a fibre

Multiply the supplied sections with their full multiplicities, once for
each place in the support. The product is a unit at the generic point.
Dividing by it makes every order on the fibre zero, so regularity of the
specialization gives the desired bound.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_mapDomain_filter_apply_le_ord_of_sections

open AlgebraicCurve

namespace Ws49
namespace LscEngine
section GenericInduction
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {k E : Type*} [Field k] [Field E] [Algebra
  k E]
open Classical in
theorem penA_mapDomain_filter_apply (r : Place K F → Place k E)
    (S : Place K F → Prop) (D : Divisor K F) (v : Place k E) :
    Finsupp.mapDomain r (D.filter S) v = ∑ W ∈ D.support with (S W ∧ r W = v), D W := by
  by_cases hit : v ∈ Set.range r
  · obtain ⟨x, rfl⟩ := hit
    rw [Finsupp.mapDomain_apply_eq_sum, Finsupp.support_filter, Finset.filter_filter]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hW).2.1]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hit]
    exact (Finset.sum_eq_zero fun W hW =>
      (hit ⟨W, (Finset.mem_filter.mp hW).2.2⟩).elim).symm

open Classical in
theorem penA_lsc_sum_le_of_slots (𝒪 : ValuationSubring F) (ρ : 𝒪 →+* E)
    (hker : ∀ x : 𝒪, ρ x ≠ 0 → IsUnit x)
    (r : Place K F → Place k E) (S : Place K F → Prop) (v : Place k E)
    (hE : ∀ (f : F) (h : f ∈ 𝒪), (∀ W, S W → r W = v → 0 ≤ W.ord f) → 0 ≤ v.ord (ρ ⟨f, h⟩))
    (hP : ∀ Q, S Q → r Q = v → ∃ (s : F) (hs : s ∈ 𝒪),
      Q.ord s = 1 ∧ (∀ W, S W → r W = v → W ≠ Q → W.ord s = 0) ∧ v.ord (ρ ⟨s, hs⟩) = 1)
    (f : F) (h : f ∈ 𝒪) (hr : ρ ⟨f, h⟩ ≠ 0)
    (D : Divisor K F) (hD : ∀ W, D W = W.ord f)
    (hreg : ∀ W, S W → r W = v → 0 ≤ D W) :
    Finsupp.mapDomain r (D.filter S) v ≤ v.ord (ρ ⟨f, h⟩) := by
  let fibre (Q : Place K F) := S Q ∧ r Q = v
  have nz (x : 𝒪) (hx : ρ x ≠ 0) : (x : F) ≠ 0 :=
    fun zero => hx ((congrArg ρ (show x = 0 from Subtype.ext zero)).trans (map_zero _))
  have product (A : Finset (Place K F)) (inside : ∀ Q ∈ A, fibre Q) :
      ∃ u : 𝒪, ρ u ≠ 0 ∧ v.ord (ρ u) = ∑ Q ∈ A, D Q ∧
        ∀ W, fibre W → W.ord (u : F) = if W ∈ A then D W else 0 := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨1, by rw [map_one]; exact one_ne_zero, ?_, fun W _ => ?_⟩
      · rw [map_one, v.ord_one, Finset.sum_empty]
      · rw [OneMemClass.coe_one, W.ord_one, ite_eq_right (Finset.notMem_empty _)]
    | @insert Q A fresh ih =>
      obtain ⟨sq, rq⟩ := inside Q (Finset.mem_insert_self Q A)
      obtain ⟨s, hs, one, away, image⟩ := hP Q sq rq
      obtain ⟨u, hu, count, orders⟩ := ih fun W hw => inside W (Finset.mem_insert_of_mem hw)
      let z : 𝒪 := ⟨s, hs⟩
      change v.ord (ρ z) = 1 at image
      have hρ : ρ z ≠ 0 := by
        intro zero
        rw [zero, v.ord_zero] at image
        exact zero_ne_one image
      let m := (D Q).toNat
      have cast : (m : ℤ) = D Q := Int.toNat_of_nonneg (hreg Q sq rq)
      refine ⟨z ^ m * u, ?_, ?_, fun W hW => ?_⟩
      · rw [map_mul, map_pow]
        exact mul_ne_zero (pow_ne_zero _ hρ) hu
      · rw [map_mul, map_pow, v.ord_mul (pow_ne_zero _ hρ) hu, ← zpow_natCast, v.ord_zpow,
          cast, image, mul_one, count, Finset.sum_insert fresh]
      · rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
        rw [W.ord_mul (pow_ne_zero _ (nz z hρ)) (nz u hu), ← zpow_natCast, W.ord_zpow,
          cast, orders W hW]
        change D Q * W.ord s + _ = _
        by_cases eq : W = Q
        · subst W
          rw [one, mul_one, ite_eq_right fresh, add_zero, ite_eq_left (Finset.mem_insert_self Q A)]
        · rw [away W hW.1 hW.2 eq, mul_zero, zero_add]
          simp only [Finset.mem_insert, eq, false_or]
  let A := D.support.filter fibre
  obtain ⟨u, hu, count, orders⟩ := product A fun Q hQ => (Finset.mem_filter.mp hQ).2
  obtain ⟨t, inverse⟩ := (hker u hu).exists_right_inv
  let g : 𝒪 := ⟨f, h⟩ * t
  have split : g * u = ⟨f, h⟩ := by
    unfold g
    rw [mul_assoc, mul_comm t u, inverse, mul_one]
  have image : ρ g * ρ u = ρ ⟨f, h⟩ := by rw [← map_mul, split]
  have hg : ρ g ≠ 0 := left_ne_zero_of_mul (image.trans_ne hr)
  have regular : 0 ≤ v.ord (ρ g) := by
    apply hE (g : F) g.property
    intro W sw rwv
    have equal : W.ord (u : F) = D W := by
      rw [orders W ⟨sw, rwv⟩]
      by_cases mem : W ∈ D.support
      · rw [ite_eq_left (show W ∈ A from Finset.mem_filter.mpr ⟨mem, sw, rwv⟩)]
      · rw [Finsupp.notMem_support_iff.mp mem, ite_self]
    have balance := W.ord_mul (nz g hg) (nz u hu)
    rw [show (g : F) * (u : F) = f from congrArg Subtype.val split, equal, hD W] at balance
    omega
  rw [penA_mapDomain_filter_apply, ← image, v.ord_mul hg hu, count]
  exact le_add_of_nonneg_left regular

end GenericInduction

end Ws49.LscEngine

open Classical in
theorem _root_.AlgebraicCurve.Place.mapDomain_filter_apply_le_ord_of_sections
    {K F : Type*} [Field K] [Field F] [Algebra K F] {k E : Type*} [Field k] [Field E] [Algebra k E]
    (𝒪 : ValuationSubring F) (ρ : 𝒪 →+* E)
    (hker : ∀ x : 𝒪, ρ x ≠ 0 → IsUnit x)
    (r : Place K F → Place k E) (S : Place K F → Prop) (v : Place k E)
    (hE : ∀ (f : F) (h : f ∈ 𝒪), (∀ W, S W → r W = v → 0 ≤ W.ord f) → 0 ≤ v.ord (ρ ⟨f, h⟩))
    (hP : ∀ Q, S Q → r Q = v → ∃ (s : F) (hs : s ∈ 𝒪),
      Q.ord s = 1 ∧ (∀ W, S W → r W = v → W ≠ Q → W.ord s = 0) ∧ v.ord (ρ ⟨s, hs⟩) = 1)
    (f : F) (h : f ∈ 𝒪) (hr : ρ ⟨f, h⟩ ≠ 0)
    (D : Divisor K F) (hD : ∀ W, D W = W.ord f)
    (hreg : ∀ W, S W → r W = v → 0 ≤ D W) :
    Finsupp.mapDomain r (D.filter S) v ≤ v.ord (ρ ⟨f, h⟩) :=
  Ws49.LscEngine.penA_lsc_sum_le_of_slots 𝒪 ρ hker r S v hE hP f h hr D hD hreg
end AlgebraicCurves.Places.Proofs.Place_mapDomain_filter_apply_le_ord_of_sections
end ProofImplementation
