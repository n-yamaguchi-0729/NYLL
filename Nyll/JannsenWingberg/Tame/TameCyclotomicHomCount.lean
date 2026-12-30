/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.CyclotomicHomCount
public import Nyll.JannsenWingberg.Tame.TameInertia
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # The cyclotomic Hom count on a finite marked tame quotient -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ProCGroups

variable {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
  (q : ℕ) (κ : Carrier q →ₜ* D) (hκ : Function.Surjective κ)

local notation "I" => Subgroup.zpowers (κ (tau q))

include hκ in
private theorem quotient_tameInertia_isCyclic [Subgroup.Normal I] : IsCyclic (D ⧸ I) := by
  let : DiscreteTopology (D ⧸ I) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let f := (ContinuousMonoidHom.quotientMk I).comp κ
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective I).comp hκ
  have hτ : f (tau q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨f (sigma q), top_unique ?_⟩
  rw [← closure_zpowers_tau_union_sigma_eq_top q f hf]
  rw [Subgroup.closure_le]
  rintro x (hx | hx)
  · have hx' : x ∈ Subgroup.zpowers (f (tau q)) := hx
    rw [hτ, Subgroup.zpowers_one_eq_bot] at hx'
    have hBot : (⊥ : Subgroup (D ⧸ I)) ≤ Subgroup.zpowers (f (sigma q)) := bot_le
    exact hBot hx'
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact Subgroup.mem_zpowers _

omit [DiscreteTopology D] in
private theorem card_tameInertia_coprime [Finite D]
    (p : ℕ) [Fact p.Prime] (hpq : p ∣ q) : Nat.Coprime p (Nat.card I) := by
  rw [Nat.card_zpowers]
  have h := orderOf_map_coprime_of_tame_relation κ.toMonoidHom (relation q)
  exact (h.of_dvd_right hpq).symm

include hκ in
/-- The actual finite tame quotient has a normal subgroup of order prime to p,
containing its marked inertia, whose quotient is cyclic of p-power order.
It is the preimage of the prime-to-p part of the existing cyclic inertia quotient. -/
theorem exists_normal_primeToP_subgroup_cyclic_primePower_quotient
    [Finite D] (p : ℕ) [Fact p.Prime] (hpq : p ∣ q) :
    ∃ (N : Subgroup D) (hN : N.Normal),
      let _ : N.Normal := hN
      ∃ a : ℕ, I ≤ N ∧ Nat.Coprime p (Nat.card N) ∧
        IsCyclic (D ⧸ N) ∧ Nat.card (D ⧸ N) = p ^ a := by
  let : Subgroup.Normal I := normal_zpowers_image_tau q κ hκ
  let Q := D ⧸ I
  let : IsCyclic Q := quotient_tameInertia_isCyclic q κ hκ
  let : CommGroup Q := IsCyclic.commGroup
  have hp : p.Prime := Fact.out
  obtain ⟨a, d, hd, hQ⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := Q)).ne' p hp.ne_one
  let H : Subgroup Q := (powMonoidHom (p ^ a) : Q →* Q).range
  let N : Subgroup D := H.comap (QuotientGroup.mk' I)
  let hN : N.Normal := inferInstanceAs (H.comap (QuotientGroup.mk' I)).Normal
  have hIN : I ≤ N := by
    intro x hx
    change (x : D ⧸ I) ∈ H
    rw [(QuotientGroup.eq_one_iff (N := I) x).mpr hx]
    exact H.one_mem
  have hPowDvd : p ^ a ∣ Nat.card Q := by
    rw [hQ]
    exact dvd_mul_right (p ^ a) d
  have hIndexH : H.index = p ^ a :=
    (IsCyclic.index_powMonoidHom_range Q (p ^ a)).trans (Nat.gcd_eq_right hPowDvd)
  have hIndexN : N.index = p ^ a :=
    (H.index_comap_of_surjective (QuotientGroup.mk'_surjective I)).trans hIndexH
  have hCardN : Nat.card N = Nat.card I * d := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a)
    calc
      Nat.card N * p ^ a = Nat.card D := by
        rw [← hIndexN]
        exact Subgroup.card_mul_index N
      _ = Nat.card I * Nat.card Q := (Subgroup.card_mul_index I).symm
      _ = (Nat.card I * d) * p ^ a := by
        rw [hQ]
        ac_rfl
  have hCoprime : Nat.Coprime p (Nat.card N) := by
    rw [hCardN]
    exact (card_tameInertia_coprime q κ p hpq).mul_right
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd)
  refine ⟨N, hN, ?_⟩
  intro instNormal
  refine ⟨a, hIN, hCoprime, ?_, hIndexN⟩
  let f : Q →* D ⧸ N := QuotientGroup.map I N (MonoidHom.id D) hIN
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨QuotientGroup.mk' I g, rfl⟩
  exact isCyclic_of_surjective f hf

include hκ in
/-- The two Hom counts for any scalar character agree on a finite tame quotient.
Inertia in the quotient has order prime to the coefficient characteristic, and
Frobenius generates the quotient by that inertia. -/
theorem card_cyclotomicLinearForms_eq_card_eigenvectors_finiteQuotient
    [Finite D] (p : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (ρ : Representation (ZMod p) D V) (χ : D →* (ZMod p)ˣ) :
    Nat.card {f : V →ₗ[ZMod p] ZMod p // ∀ g x, f (ρ g x) = (χ g : ZMod p) * f x} =
      Nat.card {x : V // ∀ g, ρ g x = (χ g : ZMod p) • x} := by
  let : Subgroup.Normal I := normal_zpowers_image_tau q κ hκ
  let : IsCyclic (D ⧸ I) := quotient_tameInertia_isCyclic q κ hκ
  have hi : (Nat.card I : ZMod p) ≠ 0 := by
    rw [Nat.card_zpowers]
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp
      (by simpa only [Nat.card_zpowers] using card_tameInertia_coprime q κ p hpq)
  exact card_cyclotomicLinearForms_eq_card_eigenvectors ρ χ I hi

end JannsenWingberg.TamePresentation
end
