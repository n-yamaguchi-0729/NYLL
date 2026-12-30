/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Counting homogeneous monomials via symmetric powers -/

@[expose] public section

universe u

namespace MvPolynomial.Macaulay

open AlgebraicGeometry.HilbertFunctor

variable (n : ℕ)

/-- All exponent vectors of total degree `e`. -/
noncomputable def Mon (e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Finsupp.finite_of_degree_eq (σ := Fin (n + 1)) e).toFinset

@[scoped simp] theorem mem_Mon (e : ℕ) (m : Fin (n + 1) →₀ ℕ) : m ∈ Mon n e ↔ m.degree = e :=
  Set.Finite.mem_toFinset (Finsupp.finite_of_degree_eq (σ := Fin (n + 1)) e)

/-- Restrict the support of a monomial to the initial segment of length `w`. -/
noncomputable def MonW (w e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Mon n e).filter fun m => ∀ i ∈ m.support, i.val < w

theorem mem_MonW (w e : ℕ) (m : Fin (n + 1) →₀ ℕ) :
    m ∈ MonW n w e ↔ m.degree = e ∧ ∀ i : Fin (n + 1), w ≤ (i : ℕ) → m i = 0 := by
  rw [MonW, Finset.mem_filter, mem_Mon, and_congr_right_iff]
  intro _
  exact ⟨fun hs i hi => by
    by_contra hn
    exact (not_lt.mpr hi) (hs i (Finsupp.mem_support_iff.mpr hn)),
    fun hz i hi => lt_of_not_ge fun h => Finsupp.mem_support_iff.mp hi (hz i h)⟩

theorem MonW_mono {w w' : ℕ} (h : w ≤ w') (e : ℕ) : MonW n w e ⊆ MonW n w' e := by
  unfold MonW
  apply Finset.monotone_filter_right
  exact fun _ _ hm i hi => (hm i hi).trans_le h

theorem MonW_of_le {w : ℕ} (h : n + 1 ≤ w) (e : ℕ) : MonW n w e = Mon n e := by
  unfold MonW
  exact Finset.filter_true_of_mem fun _ _ i _ => i.isLt.trans_le h

theorem MonW_zero_succ (e : ℕ) : MonW n 0 (e + 1) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨hd, hz⟩ := (mem_MonW n _ _ _).mp hm
  have hzero : m = 0 := Finsupp.ext fun i => hz i (Nat.zero_le _)
  exact Nat.succ_ne_zero e (hd.symm.trans (by rw [hzero]; rfl))

theorem MonW_zero_right (w : ℕ) : MonW n w 0 = {0} := by
  ext m
  rw [MonW, Finset.mem_filter, mem_Mon, Finsupp.degree_eq_zero_iff, Finset.mem_singleton]
  exact and_iff_left_of_imp fun h i hi => by
    rw [h, Finsupp.support_zero] at hi
    exact (Finset.notMem_empty i hi).elim

theorem card_MonW (w e : ℕ) (hw : w ≤ n + 1) :
    (MonW n w e).card = (w + e - 1).choose e := by
  classical
  let incl : Fin w → Fin (n + 1) := Fin.castLE hw
  have inj : Function.Injective incl :=
    fun _ _ h => Fin.ext (congrArg (fun a : Fin (n + 1) => a.val) h)
  let E := Sym.equivNatSum (Fin w) e
  suffices (Finset.univ : Finset (Sym (Fin w) e)).card = (MonW n w e).card by
    rw [← this, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  refine Finset.card_bij (fun x _ => Finsupp.mapDomain incl (E x).val) ?_ ?_ ?_
  · intro x _
    rw [mem_MonW, Finsupp.degree_mapDomain]
    refine ⟨(E x).property, fun i hi => Finsupp.mapDomain_of_notMem_range _ i ?_⟩
    rintro ⟨j, rfl⟩
    exact (not_lt.mpr hi) j.isLt
  · intro x _ y _ h
    exact E.injective (Subtype.ext (Finsupp.mapDomain_injective inj h))
  · intro m hm
    obtain ⟨hd, hz⟩ := (mem_MonW n _ _ _).mp hm
    have hr : m ∈ Set.range (Finsupp.mapDomain incl) := by
      apply (Finsupp.mem_range_mapDomain_iff incl inj m).mpr
      exact fun i hi => hz i (le_of_not_gt fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩)
    obtain ⟨a, rfl⟩ := hr
    rw [Finsupp.degree_mapDomain] at hd
    refine ⟨E.symm ⟨a, hd⟩, Finset.mem_univ _, ?_⟩
    rw [E.apply_symm_apply]

theorem card_Mon (e : ℕ) : (Mon n e).card = (n + e).choose n := by
  have hc := card_MonW n (n + 1) e le_rfl
  rwa [MonW_of_le n le_rfl, Nat.add_right_comm n 1 e, Nat.add_sub_cancel,
    ← Nat.choose_symm_add] at hc

/-- Multiplication by the variable indexed by `j` adds this vector to the exponent. -/
noncomputable def var (j : ℕ) (h : j < n + 1) : Fin (n + 1) →₀ ℕ :=
  Finsupp.single ⟨j, h⟩ 1

@[scoped simp] theorem var_apply (j : ℕ) (h : j < n + 1) (i : Fin (n + 1)) :
    var n j h i = if (i : ℕ) = j then 1 else 0 := by
  simp only [var, Finsupp.single_apply, Fin.ext_iff]

@[scoped simp] theorem degree_var (j : ℕ) (h : j < n + 1) : (var n j h).degree = 1 :=
  Finsupp.degree_single _ _

/-- Translate a block of monomials by a variable whenever that variable exists. -/
noncomputable def shift (j : ℕ) (B : Finset (Fin (n + 1) →₀ ℕ)) : Finset (Fin (n + 1) →₀ ℕ) :=
  if h : j < n + 1 then B.image (· + var n j h) else ∅

theorem shift_of_le {j : ℕ} (h : n + 1 ≤ j) (B : Finset (Fin (n + 1) →₀ ℕ)) : shift n j B = ∅ :=
  dite_eq_right (not_lt.mpr h)

theorem mem_shift {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ)) (u : Fin (n + 1) →₀ ℕ) :
    u ∈ shift n j B ↔ ∃ b ∈ B, b + var n j h = u := by
  rw [shift, dite_eq_left h, Finset.mem_image]

theorem card_shift {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ)) :
    (shift n j B).card = B.card := by
  rw [shift, dite_eq_left h]
  exact Finset.card_image_of_injective _ fun _ _ hab => add_right_cancel hab

@[scoped simp] theorem shift_empty (j : ℕ) : shift n j (∅ : Finset (Fin (n + 1) →₀ ℕ)) = ∅ := by
  by_cases hj : j < n + 1
  · rw [shift, dite_eq_left hj, Finset.image_empty]
  exact shift_of_le n (not_lt.mp hj) _

theorem shift_mono (j : ℕ) {B B' : Finset (Fin (n + 1) →₀ ℕ)} (hB : B ⊆ B') :
    shift n j B ⊆ shift n j B' := by
  by_cases hj : j < n + 1
  · rw [shift, shift, dite_eq_left hj, dite_eq_left hj]
    exact Finset.image_mono _ hB
  rw [shift_of_le n (not_lt.mp hj)]
  exact Finset.empty_subset _

theorem sub_var_add_var {j : ℕ} (h : j < n + 1) (u : Fin (n + 1) →₀ ℕ) (hu : 1 ≤ u ⟨j, h⟩) :
    u - var n j h + var n j h = u := by
  apply tsub_add_cancel_of_le
  exact Finsupp.single_le_iff.mpr hu

theorem add_var_sub_var {j : ℕ} (h : j < n + 1) (b : Fin (n + 1) →₀ ℕ) :
    b + var n j h - var n j h = b := add_tsub_cancel_right b _

theorem mem_shift_iff {j : ℕ} (h : j < n + 1) (B : Finset (Fin (n + 1) →₀ ℕ))
    (u : Fin (n + 1) →₀ ℕ) :
    u ∈ shift n j B ↔ 1 ≤ u ⟨j, h⟩ ∧ u - var n j h ∈ B := by
  rw [mem_shift n h]
  refine ⟨?_, fun h' => ⟨_, h'.2, sub_var_add_var n h u h'.1⟩⟩
  rintro ⟨a, ha, rfl⟩
  rw [add_var_sub_var, add_apply, var_apply, ite_eq_left rfl]
  exact ⟨Nat.le_add_left _ _, ha⟩

theorem degree_sub_var {j : ℕ} (h : j < n + 1) (u : Fin (n + 1) →₀ ℕ) (hu : 1 ≤ u ⟨j, h⟩) :
    (u - var n j h).degree + 1 = u.degree := by
  simpa only [map_add, degree_var] using congrArg Finsupp.degree (sub_var_add_var n h u hu)

theorem MonW_succ {j : ℕ} (h : j < n + 1) (e : ℕ) :
    MonW n (j + 1) (e + 1) = MonW n j (e + 1) ∪ shift n j (MonW n (j + 1) e) := by
  apply Finset.Subset.antisymm
  · intro m hm
    obtain ⟨hd, hz⟩ := (mem_MonW n _ _ _).mp hm
    apply Finset.mem_union.mpr
    rcases Nat.eq_zero_or_pos (m ⟨j, h⟩) with h0 | hp
    · left
      apply (mem_MonW n _ _ _).mpr
      refine ⟨hd, fun i hi => ?_⟩
      exact hi.eq_or_lt.elim (fun he => (congrArg m (Fin.ext he.symm)).trans h0) (hz i)
    · right
      rw [mem_shift_iff n h, mem_MonW]
      refine ⟨hp, Nat.succ.inj ((degree_sub_var n h m hp).trans hd), fun i hi => ?_⟩
      rw [Finsupp.coe_tsub, Pi.sub_apply, hz i hi, Nat.zero_sub]
  · refine Finset.union_subset (MonW_mono n (Nat.le_succ j) _) ?_
    intro m hm
    obtain ⟨a, ha, rfl⟩ := (mem_shift n h _ _).mp hm
    obtain ⟨hd, hz⟩ := (mem_MonW n _ _ _).mp ha
    rw [mem_MonW, map_add, degree_var, hd]
    refine ⟨rfl, fun i hi => ?_⟩
    rw [add_apply, hz i hi, zero_add, var_apply,
      ite_eq_right (ne_of_gt (show j < i.val from hi))]

theorem disjoint_MonW_shift (j e : ℕ) (B : Finset (Fin (n + 1) →₀ ℕ)) :
    Disjoint (MonW n j e) (shift n j B) := by
  by_cases hj : j < n + 1
  · refine Finset.disjoint_left.mpr fun m hm hs => ?_
    exact Nat.ne_of_gt ((mem_shift_iff n hj _ _).mp hs).1
      (((mem_MonW n _ _ _).mp hm).2 ⟨j, hj⟩ le_rfl)
  rw [shift_of_le n (not_lt.mp hj)]
  exact disjoint_bot_right

theorem degree_eq_of_mem_support (K : Type u) [Field K] {e : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsHomogeneous e) {m : Fin (n + 1) →₀ ℕ} (hm : m ∈ p.support) : m.degree = e :=
      (hp.degree_eq_sum_deg_support hm).symm

theorem finrank_piece_eq_card (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e :
  ℕ)
    (D : Finset (Fin (n + 1) →₀ ℕ)) (hD : ∀ m ∈ D, m.degree = e)
    (hJ : ∀ p : MvPolynomial (Fin (n + 1)) K, p.IsHomogeneous e →
      (p ∈ J ↔ ∀ m ∈ D, p.coeff m = 0)) :
    Module.finrank K (piece J e) = D.card := by
  classical
  let V := homogeneousSubmodule (Fin (n + 1)) K e
  let coords : V →ₗ[K] (↥D → K) := LinearMap.pi fun m => (lcoeff K m.val).comp V.subtype
  have full : LinearMap.range coords = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (↥D)).span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    refine ⟨⟨monomial m.val 1, isHomogeneous_monomial _ (hD m.val m.property)⟩, ?_⟩
    funext i
    change (monomial m.val (1 : K)).coeff i.val = Pi.basisFun K (↥D) m i
    rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
    by_cases hi : i = m
    · subst i
      simp only
    rw [ite_eq_right (fun h => hi (Subtype.ext h)), ite_eq_right hi]
  have relations : Submodule.comap V.subtype (J.restrictScalars K) = LinearMap.ker coords := by
    ext p
    change p.val ∈ J ↔ coords p = 0
    rw [hJ _ p.property]
    exact ⟨fun f => _root_.funext fun i : ↥D => f i.val i.property,
      fun f i hi => congrFun f ⟨i, hi⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ relations).trans
    (coords.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp full))).finrank_eq.trans
      ((Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe D))

end MvPolynomial.Macaulay
