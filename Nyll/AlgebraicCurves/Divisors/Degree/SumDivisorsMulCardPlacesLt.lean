/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.GenusRiemannIndexCurve
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1
public import Nyll.AlgebraicCurves.Places.Degree.FiniteSetOfDegEq
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantExtensionFinite
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqConstantExtensionFiniteDimensional
public import Nyll.AlgebraicCurves.Divisors.Degree.CardPlacesDegOneEqSumDivisors
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import StacksFrontier.NumberTheory.BombieriStepanov.UpperBound

/-! # A square-field estimate via the one-point pole filtration -/

@[expose] public section


open AlgebraicCurve Stacks.BombieriStepanov Finset

namespace AlgebraicCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Use the additive valuation convention of the Stacks point bounds. -/
private noncomputable def orderAt (P : Place k F) : AddValuation F (WithTop ℤ) := by
  classical
  refine AddValuation.of (fun f => if f = 0 then ⊤ else ↑(P.ord f))
    (ite_eq_left rfl) ?_ ?_ ?_
  · rw [ite_eq_right one_ne_zero, P.ord_one, WithTop.coe_zero]
  · intro f g
    rcases eq_or_ne f 0 with rfl | hf
    · rw [zero_add]
      exact min_le_right _ _
    rcases eq_or_ne g 0 with rfl | hg
    · rw [add_zero]
      exact min_le_left _ _
    rw [ite_eq_right hf, ite_eq_right hg]
    rcases eq_or_ne (f + g) 0 with z | z
    · rw [ite_eq_left z]
      exact le_top
    rw [ite_eq_right z]
    exact_mod_cast P.min_ord_le_ord_add hf hg z
  · intro f g
    rcases eq_or_ne f 0 with rfl | hf
    · rw [zero_mul, ite_eq_left rfl, top_add]
    rcases eq_or_ne g 0 with rfl | hg
    · rw [mul_zero, ite_eq_left rfl, add_top]
    rw [ite_eq_right hf, ite_eq_right hg, ite_eq_right (mul_ne_zero hf hg),
      P.ord_mul hf hg, WithTop.coe_add]

private theorem valueAt (P : Place k F) {x : F} (hx : x ≠ 0) :
    orderAt P x = ↑(P.ord x) := by
  classical
  exact ite_eq_right hx

private theorem digitAt (P : Place k F) (hP : P.deg = 1) :
    IsResidueRational (k := k) (orderAt P) := by
  intro f g hf hg eq
  rw [valueAt P hf, valueAt P hg] at eq
  have same := WithTop.coe_injective eq
  have unit : f / g ∈ P.toValuationSubring := by
    rw [P.integral_iff_order, div_eq_mul_inv, P.ord_mul hf (inv_ne_zero hg),
      P.ord_inv, same, add_neg_cancel]
  let c := P.evalAt (f / g)
  have vanish : P.VanishesAt (f / g - algebraMap k F c) :=
    Place.VanishesAt.of_mem_maximalIdeal
      (P.sub_evalAt_mem_maximalIdeal (P.isRational_iff_deg_eq_one.mpr hP) unit)
  refine ⟨c, ?_⟩
  rw [show f - algebraMap k F c * g = (f / g - algebraMap k F c) * g by
    rw [sub_mul, div_mul_cancel₀ _ hg], valueAt P hf]
  rcases P.vanishesAt_iff.mp vanish with z | pos
  · rw [z, zero_mul, AddValuation.map_zero]
    exact WithTop.coe_lt_top _
  · have ne : f / g - algebraMap k F c ≠ 0 := fun h => by
      rw [h, P.ord_zero] at pos
      exact lt_irrefl _ pos
    rw [valueAt P (mul_ne_zero ne hg), P.ord_mul ne hg, WithTop.coe_lt_coe, same]
    exact lt_add_of_pos_left _ pos

private theorem degreeLaw [IsCurveOver k F] :
    HasDegreeFormula (orderAt (k := k) (F := F)) Place.deg := by
  have witness (x : F) (hx : x ≠ 0) :
      ∃ D : Divisor k F, (∀ P, D P = ordZ (orderAt P) x) ∧ D.degree = 0 := by
    obtain ⟨D, hd, deg⟩ := HasPrincipalDivisors.exists_divisor (K := k) x hx
    refine ⟨D, fun P => ?_, deg⟩
    apply WithTop.coe_injective
    rw [coe_ordZ hx, valueAt P hx, hd]
  constructor
  · intro x hx
    obtain ⟨D, hd, _⟩ := witness x hx
    exact D.support.finite_toSet.subset fun P hp =>
      Finsupp.mem_support_iff.mpr (by rw [hd]; exact hp)
  · intro x hx
    obtain ⟨D, hd, deg⟩ := witness x hx
    rw [finsum_eq_sum_of_support_subset _ (s := D.support) ?_, ← deg, Divisor.degree_sum]
    · exact sum_congr rfl fun P _ => by rw [hd, mul_comm]
    · intro P hp
      exact Finsupp.mem_support_iff.mpr (by rw [hd]; exact right_ne_zero_of_mul hp)

private theorem poleCount [Finite k] [IsCurveOver k F] (base : ConstantsAreBase k F)
    (P : Place k F) (a : ℕ) :
    Nat.card (poleSpace orderAt P a) = Nat.card k ^ ell (Finsupp.single P (a : ℤ)) := by
  classical
  have : Module.Finite k (LSpace (0 : Divisor k F)) := by rw [base]; infer_instance
  have := finiteDimensional_lSpace (Finsupp.single P (a : ℤ))
  have equality : poleSpace orderAt P a =
      (LSpace (Finsupp.single P (a : ℤ)) : Set F) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · exact iff_of_true (zero_mem_poleSpace _ _) (Submodule.zero_mem _)
    change _ ↔ x ∈ LSpace _
    rw [mem_lSpace_iff_ord, or_iff_right hx]
    constructor
    · intro h Q
      by_cases e : P = Q
      · subst Q
        rw [Finsupp.single_eq_same]
        exact WithTop.coe_le_coe.mp ((valueAt P hx) ▸ h.1)
      rw [Finsupp.single_eq_of_ne (Ne.symm e), neg_zero]
      have bound := h.2 Q (Ne.symm e)
      rw [valueAt Q hx, ← WithTop.coe_zero] at bound
      exact WithTop.coe_le_coe.mp bound
    · intro h
      constructor
      · rw [valueAt P hx, WithTop.coe_le_coe]
        simpa only [Finsupp.single_eq_same] using h P
      · intro Q hn
        rw [valueAt Q hx, ← WithTop.coe_zero, WithTop.coe_le_coe]
        simpa only [Finsupp.single_eq_of_ne hn, neg_zero] using h Q
  rw [equality]
  exact Module.natCard_eq_pow_finrank

/-- Compare the dimension at the target with the first factor, so the unknown
defect of that first factor cancels. No eventual dimension formula is needed. -/
private theorem dimensionGap [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (base : ConstantsAreBase k F) (P : Place k F) (hp : P.deg = 1)
    (m n : ℕ) (hn : n = m + 1 + 2 * genusFF k F) (large : (genusFF k F + 1) ^ 2 ≤ m) :
    ell (Finsupp.single P (((m + 1) * m + n : ℕ) : ℤ)) <
      ell (Finsupp.single P (m : ℤ)) * ell (Finsupp.single P (n : ℤ)) := by
  have : PerfectField k := PerfectField.ofFinite
  have : Module.Finite k (LSpace (0 : Divisor k F)) := by rw [base]; infer_instance
  let D (i : ℕ) := Finsupp.single P (i : ℤ)
  have deg (i : ℕ) : Divisor.degree (D i) = i := by
    unfold D
    rw [Divisor.degree_single, hp, Nat.cast_one, mul_one]
  obtain ⟨γ, rr⟩ := exists_genus_riemannIndex_of_isCurveOver base
  have c := (rr 0).2
  rw [indexOfSpecialty_eq_finrank_H1, ell_zero_eq_one_of_constantsAreBase base, map_zero] at c
  have bound (i : ℕ) : i + 1 ≤ ell (D i) + genusFF k F := by
    have h := (rr (D i)).2
    rw [deg] at h
    unfold genusFF
    omega
  let t := (m + 1) * m + n
  have : Module.Finite k (LSpace (D t)) := finiteDimensional_lSpace _
  have step := ell_sub_ell_le_degree_sub_degree (D₁ := D m) (D₂ := D t) (by
    apply Finsupp.single_le_single.mpr
    exact_mod_cast (show m ≤ t by unfold t; omega))
  rw [deg, deg] at step
  change ell (D t) < ell (D m) * ell (D n)
  have lower := bound m
  have bigger := Nat.mul_le_mul_left (ell (D m))
    (show m + genusFF k F + 2 ≤ ell (D n) by have := bound n; omega)
  have product := Nat.mul_le_mul_right (m + genusFF k F + 1) lower
  have subtract : ell (D t) + m ≤ ell (D m) + (m + 1) * m + n := by
    unfold t at step ⊢
    omega
  nlinarith

section

variable [Fintype k] [IsCurveOver k F] [Algebra.EssFiniteType k F]

omit [Fintype k] in
/-- The coefficient vectors are indexed by actual orders in the second space.
The first space serves both as coefficient space and as reference for the
target dimension. -/
private theorem relationAt [Finite k] (base : ConstantsAreBase k F) (Q : Place k F) (hq : Q.deg = 1)
    (p e m n : ℕ) [Fact p.Prime] [CharP F p] (hm : p ^ e = m + 1)
    (hn : n = m + 1 + 2 * genusFF k F) (large : (genusFF k F + 1) ^ 2 ≤ m) :
    ∃ (J : Finset ℤ) (a b : J → F), (∃ i, a i ≠ 0) ∧
      (∀ i, a i ∈ poleSpace orderAt Q m) ∧ (∀ i, b i ∈ poleSpace orderAt Q n) ∧
      (∀ i, b i ≠ 0) ∧ (∀ i, ordZ (orderAt Q) (b i) = i.val) ∧
      ∑ i, a i ^ p ^ e * b i = 0 := by
  classical
  let := Fintype.ofFinite k
  let V := poleSpace orderAt Q
  have finite (j : ℕ) : (V j).Finite :=
    (finite_and_natCard_poleSpace_le degreeLaw hq (digitAt Q hq) j).1
  have orders : (V n \ {0}).Finite := (finite n).sdiff
  let J := (orders.image (ordZ (orderAt Q))).toFinset
  have appears (i : J) : ∃ b ∈ V n, b ≠ 0 ∧ ordZ (orderAt Q) b = i.val := by
    obtain ⟨b, ⟨mem, ne⟩, eq⟩ := (Set.Finite.mem_toFinset _).mp i.property
    exact ⟨b, mem, ne, eq⟩
  choose b hb bn bo using appears
  have enough : ell (Finsupp.single Q (n : ℤ)) ≤ J.card := by
    have h := (finite_and_natCard_le_of_ordZ_mem (digitAt Q hq) (V n)
      (zero_mem_poleSpace _ _) (fun _ hx _ hy c => sub_mem_poleSpace hx hy c) J
      (fun x hx h0 => (Set.Finite.mem_toFinset _).mpr ⟨x, ⟨hx, h0⟩, rfl⟩)).2
    rw [show Nat.card (V n) = _ from poleCount base Q n, Nat.card_eq_fintype_card] at h
    exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card : 1 < Fintype.card k)).mp h
  let transform (u : J → V m) : V (p ^ e * m + n) :=
    ⟨∑ i, (u i : F) ^ p ^ e * b i, sum_mem_poleSpace univ fun i _ =>
      mul_mem_poleSpace (pow_mem_poleSpace (u i).property _) (hb i)⟩
  have collision : ¬Function.Injective transform := by
    intro inj
    have : Finite (V m) := (finite m).to_subtype
    have : Finite (V (p ^ e * m + n)) := (finite _).to_subtype
    have card := Nat.card_le_card_of_injective transform inj
    rw [Nat.card_fun, Nat.card_eq_finsetCard, show Nat.card (V m) = _ from poleCount base Q m,
      show Nat.card (V (p ^ e * m + n)) = _ from poleCount base Q _, ← pow_mul, hm,
      Nat.card_eq_fintype_card] at card
    have le := (Nat.pow_le_pow_iff_right (Fintype.one_lt_card : 1 < Fintype.card k)).mp card
    exact (dimensionGap base Q hq m n hn large).not_ge ((Nat.mul_le_mul_left _ enough).trans le)
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨u, v, eq, ne⟩ := collision
  refine ⟨J, fun i => (u i : F) - v i, b, ?_, fun i =>
    sub_mem_poleSpace' (u i).property (v i).property, hb, bn, bo, ?_⟩
  · by_contra! h
    exact ne (funext fun i => Subtype.ext (sub_eq_zero.mp (h i)))
  · simp only [sub_pow_char_pow, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrArg Subtype.val eq)

/-- Zero estimates with a single marked pole, using Stacks for the valuation
of the auxiliary function at every other rational place. -/
private theorem squareBound (base : ConstantsAreBase k F) (p e : ℕ) [Fact p.Prime] [CharP F p]
    (card : Fintype.card k = p ^ e * p ^ e)
    (large : (genusFF k F + 1) ^ 2 < p ^ e) :
    Nat.card {W : Place k F | W.deg = 1} ≤
      p ^ e * p ^ e + (2 * genusFF k F + 1) * p ^ e := by
  classical
  let S := (Place.finite_setOf_deg_eq k F 1).toFinset
  rw [Nat.card_eq_card_finite_toFinset (Place.finite_setOf_deg_eq k F 1)]
  have point (P) (h : P ∈ S) : P.deg = 1 := (Set.Finite.mem_toFinset _).mp h
  rcases S.eq_empty_or_nonempty with empty | ⟨Q, hQ⟩
  · change S.card ≤ _
    rw [empty, card_empty]
    exact Nat.zero_le _
  have hq := point Q hQ
  let m := p ^ e - 1
  let n := m + 1 + 2 * genusFF k F
  have hm : p ^ e = m + 1 := by unfold m; omega
  obtain ⟨J, a, b, nonzero, ha, hb, bn, ord, relation⟩ :=
    relationAt base Q hq p e m n hm rfl (by unfold m; omega)
  let X := ∑ i, a i * b i ^ p ^ e
  have nonvanishing : X ≠ 0 := by
    apply sum_ne_zero_of_val_injOn (orderAt Q)
    · obtain ⟨i, hi⟩ := nonzero
      exact ⟨i, mem_univ _, mul_ne_zero hi (pow_ne_zero _ (bn i))⟩
    · intro i _ j _ hi hj eq
      have distinct (i j : J) (hi : a i ≠ 0) (hj : a j ≠ 0) (lt : i.val < j.val) :
          ordZ (orderAt Q) (a i * b i ^ p ^ e) < ordZ (orderAt Q) (a j * b j ^ p ^ e) := by
        rw [ordZ_mul hi (pow_ne_zero _ (bn i)), ordZ_mul hj (pow_ne_zero _ (bn j)),
          ordZ_pow (bn i), ordZ_pow (bn j), ord, ord]
        have a₁ := (mem_Icc.mp (ordZ_mem_Icc_of_mem_poleSpace degreeLaw hq (ha i) hi)).2
        have a₂ := (mem_Icc.mp (ordZ_mem_Icc_of_mem_poleSpace degreeLaw hq (ha j) hj)).1
        have step := mul_le_mul_of_nonneg_left (show i.val + 1 ≤ j.val by omega)
          (Int.natCast_nonneg (p ^ e))
        have cast : ((p ^ e : ℕ) : ℤ) = m + 1 := by exact_mod_cast hm
        linarith
      rw [← coe_ordZ hi, ← coe_ordZ hj] at eq
      have same := WithTop.coe_injective eq
      rcases lt_trichotomy i.val j.val with lt | eq | gt
      · exact False.elim ((distinct i j (left_ne_zero_of_mul hi)
          (left_ne_zero_of_mul hj) lt).ne same)
      · exact Subtype.ext eq
      · exact False.elim ((distinct j i (left_ne_zero_of_mul hj)
          (left_ne_zero_of_mul hi) gt).ne same.symm)
  have pole : X ∈ poleSpace orderAt Q (m + p ^ e * n) :=
    sum_mem_poleSpace univ fun i _ => mul_mem_poleSpace (ha i) (pow_mem_poleSpace (hb i) _)
  have zeros (P : Place k F) (hp : P ∈ S.erase Q) :
      (1 : ℤ) ≤ P.deg * ordZ (orderAt P) X := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hp
    have d := point P mem
    have val := le_val_auxiliary p e (orderAt P) univ a b b b
      (fun i _ => (ha i).2 P ne)
      (fun i _ => by rw [sub_self, AddValuation.map_zero]; exact le_top)
      (fun i _ => one_le_val_sub_pow_card p e card (digitAt P d) ((hb i).2 P ne)) relation
    have power : X ^ p ^ e = ∑ i, a i ^ p ^ e * b i ^ (p ^ e * p ^ e) := by
      unfold X
      rw [sum_pow_char_pow]
      exact sum_congr rfl fun i _ => by rw [mul_pow, pow_mul]
    rw [← power, AddValuation.map_pow, ← coe_ordZ nonvanishing, ← WithTop.coe_nsmul,
      WithTop.coe_le_coe, nsmul_eq_mul] at val
    rw [d, Nat.cast_one, one_mul]
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using val)
      (show 0 < ((p ^ e : ℕ) : ℤ) by omega)
  have total := sum_ordZ_le_zero degreeLaw nonvanishing S fun P out =>
    WithTop.coe_le_coe.mp (by
      rw [WithTop.coe_zero, coe_ordZ nonvanishing]
      exact pole.2 P fun eq => out (eq.symm ▸ hQ))
  rw [← add_sum_erase S _ hQ, hq, Nat.cast_one, one_mul] at total
  have lower := sum_le_sum zeros
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hQ] at lower
  have bound := (mem_Icc.mp (ordZ_mem_Icc_of_mem_poleSpace degreeLaw hq pole nonvanishing)).1
  change S.card ≤ _
  have le : S.card ≤ m + p ^ e * n + 1 := by omega
  exact le.trans (by unfold n; rw [hm]; exact le_of_eq (by ring))

end

end AlgebraicCurve

theorem _root_.AlgebraicCurve.sum_divisors_mul_card_places_lt_of_even
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) (r : ℕ) (hr : Even r)
    (hq : (AlgebraicCurve.genusFF k F + 1) ^ 4 < Nat.card k ^ r) :
    ((∑ d ∈ Nat.divisors r,
        d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d} : ℕ) : ℝ) <
      (Nat.card k : ℝ) ^ r + 1 +
        (2 * (AlgebraicCurve.genusFF k F : ℝ) + 1) * Real.sqrt (Nat.card k : ℝ) ^ r := by
  classical
  obtain ⟨u, hu⟩ := hr
  have positive : 0 < r := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, pow_zero] at hq
    exact (Nat.one_le_pow _ _ (Nat.succ_pos _)).not_gt hq
  obtain ⟨K, E, _, _, _, _, _, _, _, _, _, _, _, _, degree, gen, base⟩ :=
    exists_constantFieldExtension_of_finite k F hC r positive
  have : Fintype k := Fintype.ofFinite k
  have : Fintype K := Fintype.ofFinite K
  have : PerfectField k := PerfectField.ofFinite
  have : Module.Finite k K := Module.Finite.of_finite
  have : Algebra.IsSeparable k K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have closed (y : F) (hy : IsAlgebraic k y) : y ∈ (algebraMap k F).range := by
    have sectionZero : y ∈ LSpace (0 : Divisor k F) := by
      exact mem_lSpace_iff_ord.mpr (.inr fun v => by
        rw [zero_apply, neg_zero, Place.ord_eq_zero_of_isAlgebraic v hy])
    rw [hC] at sectionZero
    exact sectionZero
  have genus := genusFF_eq_of_constantFieldExtension_of_finiteDimensional
    (K := k) (K' := K) (F' := E) gen closed
  have points := card_places_deg_one_eq_sum_divisors_of_constantFieldExtension
    (k := k) (k' := K) (F' := E) gen closed
  rw [degree] at points
  obtain ⟨p, cp, a, prime, size⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨prime⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let e := (a : ℕ) * u
  have root : Nat.card k ^ u = p ^ e := by rw [Nat.card_eq_fintype_card, size, ← pow_mul]
  have square : Nat.card k ^ r = p ^ e * p ^ e := by rw [hu, pow_add, root]
  have card : Fintype.card K = p ^ e * p ^ e := by
    rw [← square, ← degree, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank
  have threshold : (genusFF K E + 1) ^ 2 < p ^ e := by
    rw [genus]
    apply (Nat.pow_lt_pow_iff_left two_ne_zero).mp
    rw [← pow_mul, sq (p ^ e), ← square]
    exact hq
  have result := squareBound base p e card threshold
  rw [points, genus, ← square, ← root] at result
  have realRoot : Real.sqrt (Nat.card k : ℝ) ^ r = (Nat.card k : ℝ) ^ u := by
    rw [hu, ← two_mul, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [realRoot]
  have cast := (Nat.cast_le (α := ℝ)).mpr result
  push_cast at cast ⊢
  linarith
