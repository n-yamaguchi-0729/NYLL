/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanHomogeneousMemSpan
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Choose
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous

/-!
# Lifting relations modulo a linear form

In positive degree, relations generated in degrees zero and one are generated
by linear relations alone. Each linear relation modulo the form lifts to an
actual linear relation after subtracting a multiple of the form. This gives
a single reduction step for both ideal membership and relations.
-/

@[expose] public section

universe u

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span

namespace GotzRegB

open MvPolynomial
open MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span.GotzRegD
  (exists_eq_sum_X_mul)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) K

private theorem fixed_component {p : P} {m : ℕ} (hp : p.IsHomogeneous m) :
    homogeneousComponent m p = p := by
  rw [homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule _ K m from hp),
    ite_eq_left rfl]

theorem homogeneousComponent_mul_of_lt {G : MvPolynomial (Fin (n + 1)) K} {m : ℕ} (hG :
  G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hd : d < m) :
    homogeneousComponent d (a * G) = 0 := by
  rw [← MvPolynomial.decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le
    (𝒜 := homogeneousSubmodule (Fin (n + 1)) K) (a := a)
    (show G ∈ homogeneousSubmodule (Fin (n + 1)) K m from hG) hd.not_ge

theorem isHomogeneous_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) {N : ℕ} (h : (ℓ * w).IsHomogeneous (N + 1)) : w.IsHomogeneous N := by
  have eq : homogeneousComponent N w * ℓ = w * ℓ := by
    rw [← homogeneousComponent_mul_of_isHomogeneous_right hℓ, mul_comm w ℓ,
      add_comm 1, fixed_component h]
  have hom := homogeneousComponent_isHomogeneous N w
  rw [mul_right_cancel₀ hℓ0 eq] at hom
  exact hom

theorem eq_zero_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) (h : (ℓ * w).IsHomogeneous 0) : w = 0 := by
  refine (mul_eq_zero.mp (show ℓ * w = 0 from ?_)).resolve_left hℓ0
  exact (fixed_component h).symm.trans (by
    rw [mul_comm]
    exact homogeneousComponent_mul_of_lt hℓ w Nat.zero_lt_one)

theorem exists_hom_coeffs {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) {m : ℕ}
    (hF : ∀ i, (F i).IsHomogeneous m) {p : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hp : p.IsHomogeneous (m + k)) (h : p ∈ Ideal.span (Set.range F)) :
    ∃ c : Fin g → MvPolynomial (Fin (n + 1)) K, (∀ i, (c i).IsHomogeneous k) ∧ ∑ i, c i * F i = p
      := by
  obtain ⟨v, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun i => homogeneousComponent k (v i), fun _ => homogeneousComponent_isHomogeneous _ _,
    ?_⟩
  refine Eq.trans ?_ (fixed_component hp)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (homogeneousComponent_mul_of_isHomogeneous_right (hF i) (v i) k).symm

theorem exists_hom_coeffs_span {g : ℕ} {T : Set (Fin g → MvPolynomial (Fin (n + 1)) K)}
    (deg : (Fin g → MvPolynomial (Fin (n + 1)) K) → ℕ) (hT : ∀ τ ∈ T, ∀ i, (τ i).IsHomogeneous (deg
      τ))
    {c : Fin g → MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hc : ∀ i, (c i).IsHomogeneous d)
    (h : c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K) T) :
    ∃ (N : ℕ) (τ : Fin N → (Fin g → MvPolynomial (Fin (n + 1)) K)) (a : Fin N → MvPolynomial (Fin
      (n + 1)) K),
      (∀ j, τ j ∈ T) ∧ (∀ j, deg (τ j) ≤ d → (a j).IsHomogeneous (d - deg (τ j))) ∧
      (∀ j, d < deg (τ j) → a j = 0) ∧ c = ∑ j, a j • τ j := by
  classical
  obtain ⟨N, a, b, sum⟩ := Submodule.mem_span_set'.mp h
  let v := fun j => (b j).val
  have parts (j : Fin N) : ∃ r : P,
      (deg (v j) ≤ d → r.IsHomogeneous (d - deg (v j))) ∧
      (d < deg (v j) → r = 0) ∧
      ∀ i, homogeneousComponent d (a j * v j i) = r * v j i := by
    have hom : ∀ i, (v j i).IsHomogeneous (deg (v j)) := hT _ (b j).property
    rcases le_or_gt (deg (v j)) d with le | gt
    · refine ⟨homogeneousComponent (d - deg (v j)) (a j),
        fun _ => homogeneousComponent_isHomogeneous _ _, fun lt => (lt.not_ge le).elim, ?_⟩
      intro i
      have shift := homogeneousComponent_mul_of_isHomogeneous_right (hom i) (a j) (d - deg (v j))
      rw [show deg (v j) + (d - deg (v j)) = d by omega] at shift
      exact shift
    · refine ⟨0, fun le => (gt.not_ge le).elim, fun _ => rfl, fun i => ?_⟩
      rw [zero_mul]
      exact homogeneousComponent_mul_of_lt (hom i) _ gt
  choose r hr hz proj using parts
  refine ⟨N, v, r, fun j => (b j).property, hr, hz, ?_⟩
  funext i
  refine (fixed_component (hc i)).symm.trans ?_
  rw [← sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  exact Finset.sum_congr rfl fun j _ => proj j i

theorem mem_of_forall_mem (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {m : ℕ}
    (h : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m → f ∈ I) :
    ∀ (j : ℕ) (f : MvPolynomial (Fin (n + 1)) K), f.IsHomogeneous (m + j) → f ∈ I
    := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    obtain ⟨v, degree, eq⟩ := exists_eq_sum_X_mul (m + j) p hp
    rw [eq]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (ih _ (degree i))

theorem sum_mul_mem_span {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (c : Fin g → MvPolynomial (Fin (n + 1)) K) : ∑ i, c i * F i ∈ Ideal.span (Set.range F) :=
  Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩

section Lifting

variable {g m : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
  (ℓ : MvPolynomial (Fin (n + 1)) K)

/-- Actual relations generated by those of degree at most one. -/
noncomputable def lowRelations : Submodule P (Fin g → P) :=
  Submodule.span P {v : Fin g → P | (∃ j ≤ 1, ∀ i, (v i).IsHomogeneous j) ∧ ∑ i, v i * F i = 0}

/-- The linear combinations of low-degree syzygies vanish. -/
theorem lowRelations_zero {v : Fin g → P} (hv : v ∈ lowRelations F) :
    Fintype.linearCombination P F v = 0 := by
  have below : lowRelations F ≤ LinearMap.ker (Fintype.linearCombination P F) :=
    Submodule.span_le.mpr fun _ h => h.2
  exact below hv

private theorem positive_span {d : ℕ} {c : Fin g → P}
    (hc : ∀ i, (c i).IsHomogeneous (d + 1))
    (span : c ∈ Submodule.span P {v : Fin g → P |
      (∃ j ≤ 1, ∀ i, (v i).IsHomogeneous j) ∧ ∑ i, v i * F i ∈ Ideal.span {ℓ}}) :
    c ∈ Submodule.span P {v : Fin g → P |
      (∀ i, (v i).IsHomogeneous 1) ∧ ∑ i, v i * F i ∈ Ideal.span {ℓ}} := by
  classical
  let L := Submodule.span P {v : Fin g → P |
    (∀ i, (v i).IsHomogeneous 1) ∧ ∑ i, v i * F i ∈ Ideal.span {ℓ}}
  obtain ⟨N, a, b, sum⟩ := Submodule.mem_span_set'.mp span
  have term (j : Fin N) :
      (fun i => homogeneousComponent (d + 1) (a j * (b j).val i)) ∈ L := by
    let v := (b j).val
    obtain ⟨⟨k, le, deg⟩, rel⟩ := (b j).property
    change ∀ i, (v i).IsHomogeneous k at deg
    change (fun i => homogeneousComponent (d + 1) (a j * v i)) ∈ L
    have proj {r : ℕ} (eq : d + 1 = k + r) :
        (fun i => homogeneousComponent (d + 1) (a j * v i)) =
          homogeneousComponent r (a j) • v := by
      funext i
      rw [eq]
      exact homogeneousComponent_mul_of_isHomogeneous_right (deg i) (a j) r
    rcases Nat.eq_zero_or_pos k with zero | pos
    · rw [proj (r := d + 1) (by omega)]
      obtain ⟨q, _, decomp⟩ := exists_eq_sum_X_mul d _
        (homogeneousComponent_isHomogeneous (d + 1) (a j))
      rw [decomp, Finset.sum_smul]
      apply L.sum_mem
      intro t _
      rw [mul_comm, mul_smul]
      apply L.smul_mem
      apply Submodule.subset_span
      refine ⟨fun i => ?_, ?_⟩
      · rw [zero] at deg
        exact (isHomogeneous_X K t).mul (deg i)
      · change Fintype.linearCombination P F ((X t : P) • v) ∈ Ideal.span {ℓ}
        rw [map_smul]
        exact Submodule.smul_mem _ _ rel
    · rw [proj (r := d) (by omega)]
      have one : k = 1 := by omega
      rw [one] at deg
      exact L.smul_mem _ (Submodule.subset_span ⟨deg, rel⟩)
  have eq : c = ∑ j, fun i => homogeneousComponent (d + 1) (a j * (b j).val i) := by
    funext i
    refine (fixed_component (hc i)).symm.trans ?_
    rw [← sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  rw [eq]
  exact L.sum_mem fun j _ => term j

/-- Lift a positive-degree relation modulo the linear form, leaving a homogeneous
remainder one degree lower after division by the form. -/
theorem lift_relation (hF : ∀ i, (F i).IsHomogeneous m) (hℓ : ℓ.IsHomogeneous 1) (hne : ℓ ≠ 0)
    (hcol : ∀ f : P, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    {d : ℕ} {c : Fin g → P} (hc : ∀ i, (c i).IsHomogeneous (d + 1))
    (span : c ∈ Submodule.span P {v : Fin g → P |
      (∃ j ≤ 1, ∀ i, (v i).IsHomogeneous j) ∧ ∑ i, v i * F i ∈ Ideal.span {ℓ}}) :
    ∃ v : Fin g → P, (∀ i, (v i).IsHomogeneous d) ∧ c - ℓ • v ∈ lowRelations F := by
  classical
  let T := {v : Fin g → P |
    (∀ i, (v i).IsHomogeneous 1) ∧ ∑ i, v i * F i ∈ Ideal.span {ℓ}}
  have linearTerms : ∀ v ∈ T, ∀ i, (v i).IsHomogeneous 1 := fun _ h => h.1
  obtain ⟨N, t, a, ht, ha, _, eq⟩ :=
    exists_hom_coeffs_span (fun _ => 1) linearTerms hc (positive_span F ℓ hc span)
  let E := Fintype.linearCombination P F
  have lift (j : Fin N) : ∃ b : Fin g → P,
      (∀ i, (b i).IsHomogeneous 0) ∧ t j - ℓ • b ∈ lowRelations F := by
    obtain ⟨linear, rel⟩ := ht j
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp rel
    have prod : ℓ * w = E (t j) := (mul_comm _ _).trans hw
    have deg : w.IsHomogeneous m := by
      apply isHomogeneous_of_linear_mul hℓ hne
      rw [prod]
      change (∑ i, t j i * F i).IsHomogeneous (m + 1)
      rw [add_comm m]
      exact IsHomogeneous.sum Finset.univ (fun i => t j i * F i) _ fun i _ => (linear i).mul (hF i)
    obtain ⟨b, hb, eb⟩ := exists_hom_coeffs F hF (k := 0) deg
      (hcol w deg (by rw [prod]; exact sum_mul_mem_span F (t j)))
    refine ⟨b, hb, Submodule.subset_span ⟨⟨1, le_rfl, fun i => ?_⟩, ?_⟩⟩
    · exact (linear i).sub (hℓ.mul (hb i))
    · change E (t j - ℓ • b) = 0
      have evb : E b = w := eb
      rw [map_sub, map_smul, evb, smul_eq_mul, prod, sub_self]
  choose b hb good using lift
  refine ⟨∑ j, a j • b j, ?_, ?_⟩
  · intro i
    rw [Finset.sum_apply]
    refine IsHomogeneous.sum Finset.univ (fun j => (a j • b j) i) d fun j _ => ?_
    have adj : (a j).IsHomogeneous d := by
      simpa only [Nat.add_sub_cancel] using ha j (Nat.succ_pos d)
    exact adj.mul (hb j i)
  · rw [eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply (lowRelations F).sum_mem
    intro j _
    rw [smul_comm ℓ, ← smul_sub]
    exact (lowRelations F).smul_mem _ (good j)

end Lifting

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (k : ℕ) (hk : m ≤ k) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous k)
    (h : ℓ * f ∈ Ideal.span (Set.range F)) : f ∈ Ideal.span (Set.range F) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases zero : ℓ = 0
  · subst ℓ
    exact mem_of_forall_mem _ (fun p hp => hcol p hp (by rw [zero_mul]; exact Ideal.zero_mem _))
      d f hf
  have prod : (ℓ * f).IsHomogeneous (m + (d + 1)) := by
    convert hℓ.mul hf using 1
    omega
  obtain ⟨c, hc, eq⟩ := exists_hom_coeffs F hF prod h
  obtain ⟨v, _, hv⟩ := lift_relation F ℓ hF hℓ zero hcol hc (hrel _ c hc (by
    rw [eq]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  have ev := lowRelations_zero F hv
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ev
  have cancel : f = Fintype.linearCombination P F v := mul_left_cancel₀ zero (eq.symm.trans ev)
  rw [cancel]
  exact sum_mul_mem_span F v

end GotzRegB

open MvPolynomial in
theorem _root_.MvPolynomial.mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span
    (n m g : ℕ) (K : Type u) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (k : ℕ) (hk : m ≤ k) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous k)
    (h : ℓ * f ∈ Ideal.span (Set.range F)) : f ∈ Ideal.span (Set.range F) :=
  GotzRegB.main m g F hF ℓ hℓ hcol hrel k hk f hf h
end MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
