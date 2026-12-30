/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero

/-! # Simultaneously independent evaluations

Choose a first block on which every point is independent for every divisor.
Pass the enlarged family of all possible residual divisors to the next stage.
This allows the remaining blocks to work uniformly over the choices already made.
-/

public section

namespace AlgebraicCurve.RROpens

universe u v w

section

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  {ι : Type w} (B : ι → Finset (Place K F))
  (rational : ∀ i, ∀ v ∈ B i, v.deg = 1)
  (disjoint : ∀ i j, i ≠ j → Disjoint (B i) (B j))

include rational disjoint in
private theorem exceptional_blocks (S : Finset ι) (D : Divisor K F) (pos : 0 < ell D)
    (ρ : ℕ) (bound : D.degree ≤ ρ) :
    ∃ U : Finset ι, U.card ≤ ρ ∧ ∀ i ∈ S, i ∉ U →
      ∀ p ∈ B i, ell (D - Finsupp.single p 1) + 1 = ell D := by
  classical
  let U := S.filter fun i => ∃ p ∈ B i, ell (D - Finsupp.single p 1) + 1 ≠ ell D
  refine ⟨U, ?_, fun i hi outside p hp => by
    by_contra fail
    exact outside (Finset.mem_filter.mpr ⟨hi, p, hp, fail⟩)⟩
  have bad (i : ↥U) := (Finset.mem_filter.mp i.property).2
  choose point member fails using bad
  have inj : Function.Injective point := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (disjoint i j ne) (member i) (eq.symm ▸ member j)
  let T := Finset.univ.image point
  have size : T.card = U.card := by
    unfold T
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
  have rat : ∀ p ∈ T, p.deg = 1 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact rational i _ (member i)
  by_contra! big
  obtain ⟨A, sub, card, drop⟩ := select_independent_points T rat D (by omega) 1 pos
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp card
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (sub (Finset.mem_singleton_self p))
  rw [Finset.sum_singleton] at drop
  exact fails i drop

include rational disjoint in
private theorem select_blocks {b : ℕ} (bpos : 1 ≤ b) (width : ∀ i, (B i).card ≤ b)
    (ρ : ℕ) (e : ℕ) (S : Finset ι) :
    ∀ {N : ℕ} (D : Fin N → Divisor K F), (∀ k, e ≤ ell (D k)) →
      (∀ k, (D k).degree ≤ ρ) → N * ρ * b ^ e + e < S.card →
      ∃ a : Fin e → ι, Function.Injective a ∧ (∀ j, a j ∈ S) ∧
        ∀ k, ∀ v : Fin e → Place K F, (∀ j, v j ∈ B (a j)) →
          ell (D k - ∑ j, Finsupp.single (v j) 1) + e = ell (D k) := by
  classical
  induction e generalizing S with
  | zero =>
    intro N D _ _ _
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun k v _ => by
      rw [Fin.sum_univ_zero, sub_zero, add_zero]⟩
  | succ e ih =>
    intro N D dim deg many
    choose U small good using fun k =>
      exceptional_blocks B rational disjoint S (D k) (by have := dim k; omega) ρ (deg k)
    have few : (Finset.univ.biUnion U).card < S.card := by
      apply lt_of_le_of_lt Finset.card_biUnion_le
      calc
        ∑ k, (U k).card ≤ ∑ _k : Fin N, ρ := Finset.sum_le_sum fun k _ => small k
        _ = N * ρ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ < S.card := by
          have := Nat.le_mul_of_pos_right (N * ρ) (pow_pos bpos (e + 1))
          omega
    obtain ⟨i, hi, avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card few
    have step (k) (p) (hp : p ∈ B i) :=
      good k i hi (fun h => avoid (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)) p hp
    let I := Fin N × ↥(B i)
    let idx := Fintype.equivFin I
    let residual (z : I) := D z.1 - Finsupp.single (z.2 : Place K F) 1
    have rank (z : I) : e ≤ ell (residual z) := by
      have eq := step z.1 z.2 z.2.property
      have := dim z.1
      unfold residual
      omega
    have degree (z : I) : (residual z).degree ≤ ρ := by
      unfold residual
      rw [map_sub, Divisor.degree_single, rational i _ z.2.property, Nat.cast_one, mul_one]
      have := deg z.1
      omega
    have enough : Fintype.card I * ρ * b ^ e + e < (S.erase i).card := by
      have count : Fintype.card I ≤ N * b := by
        unfold I
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
        exact Nat.mul_le_mul_left N (width i)
      have le : Fintype.card I * ρ * b ^ e ≤ N * ρ * b ^ (e + 1) := by
        calc
          _ ≤ N * b * ρ * b ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)
          _ = _ := by rw [pow_succ]; ring
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨a, inj, mem, rest⟩ := ih (S.erase i) (residual ∘ idx.symm)
      (fun j => rank (idx.symm j)) (fun j => degree (idx.symm j)) enough
    refine ⟨Fin.cons i a, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, inj⟩
      rintro ⟨j, eq⟩
      exact (Finset.mem_erase.mp (mem j)).1 eq
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero]
        exact hi
      · rw [Fin.cons_succ]
        exact (Finset.mem_erase.mp (mem l)).2
    · intro k v hv
      have head : v 0 ∈ B i := by simpa only [Fin.cons_zero] using hv 0
      let z : I := (k, ⟨v 0, head⟩)
      have tail := rest (idx z) (fun j => v j.succ)
        (fun j => by simpa only [Fin.cons_succ] using hv j.succ)
      rw [Function.comp_apply, idx.symm_apply_apply] at tail
      rw [Fin.sum_univ_succ, ← sub_sub, ← add_assoc]
      exact (congrArg (· + 1) tail).trans (step k _ head)

end

theorem exists_injective_forall_forall_mem_ell_sub_sum_single_add_eq_ell_of_lt_card
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    {N : ℕ} (D : Fin N → Divisor K F) (e ρ : ℕ)
    (hℓ : ∀ k, e ≤ ell (D k)) (hdeg : ∀ k, Divisor.degree (D k) ≤ ρ)
    {ι : Type w} [Fintype ι] (B : ι → Finset (Place K F))
    (hB : ∀ i, ∀ v ∈ B i, v.deg = 1) (hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i'))
    {b : ℕ} (hb1 : 1 ≤ b) (hb : ∀ i, (B i).card ≤ b)
    (hcard : N * ρ * b ^ e + e < Fintype.card ι) :
    ∃ a : Fin e → ι, Function.Injective a ∧
      ∀ k, ∀ v : Fin e → Place K F, (∀ j, v j ∈ B (a j)) →
        ell (D k - ∑ j : Fin e, Finsupp.single (v j) 1) + e = ell (D k) := by
  obtain ⟨a, inj, _, ok⟩ := select_blocks B hB hdisj hb1 hb ρ e Finset.univ D hℓ hdeg
    (by rw [Finset.card_univ]; exact hcard)
  exact ⟨a, inj, ok⟩

end AlgebraicCurve.RROpens
