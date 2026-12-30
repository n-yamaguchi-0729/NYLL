/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Degree.DegNeZeroFiniteDimensionalAdjoin
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Nyll.AlgebraicCurves.Places.GramDenominatorMulTable
public import Nyll.AlgebraicCurves.Places.Differentials.UniformizingSeparatingForm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroNotMem
import Nyll.AlgebraicCurves.Places.Orders.IsIntegralAdjoinOrdEqOneOrdEqZero
import Nyll.AlgebraicCurves.Places.ValuationRings.IsIntegralAdjoinMemToValuationSubring
import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
import Nyll.AlgebraicCurves.Divisors.Maps.MapFibers
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Symmetric equations for a space of functions with prescribed poles

Use the filtration on the coefficient space to treat the exceptional places.
Its distinct steps have distinct ranks, even when the pole orders are not
bounded in advance. On the affine complement test a function by multiplying
by the characteristic products of a finite family of separating forms.
-/

noncomputable section

namespace AlgebraicCurve.Divisor.SymmetricEquations

open Polynomial
open AlgebraicCurves.Places.Proofs.Place_exists_gram_denominator_of_mulTable.mwGSolM
open AlgebraicCurves.Places.Proofs.Place_exists_uniformizing_separating_form.AlgebraicCurve.Place
open AlgebraicCurves.Places.Proofs
open Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div
open ModularCurve.Ws49.N3 (aeval_mem)
open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_isPrincipal_of_degree_eq_zero
open AlgebraicCurve.RationalFunctionField.W2B (ord_prod)
open AlgebraicCurves.Divisors.Proofs.Divisor_exists_pullbackAlong_single_one_eq_sum.PullbackEnum

variable {K k F : Type*} [Field K] [Field k] [Field F] [Algebra K k] [Algebra k F]
  {n a m r : ℕ} {j : F}

section FiniteConditions

variable {I : Type*}

variable [Fintype I] in
theorem present (V : Submodule k (I → k)) :
    ∃ (d : ℕ) (Y : Fin d → I → k), ∀ x, (∀ i, ∑ c, Y i c * x c = 0) ↔ x ∈ V := by
  classical
  let B := Module.finBasis k ((I → k) ⧸ V)
  let f := B.equivFun.toLinearMap.comp V.mkQ
  let A := LinearMap.toMatrix' f
  refine ⟨_, A, fun x => ?_⟩
  have e : A.mulVec x = B.equivFun (V.mkQ x) := by
    change Matrix.toLin' A x = f x
    exact congrArg (fun z : (I → k) →ₗ[k] _ => z x) (LinearMap.toMatrix'.symm_apply_apply f)
  change (∀ i, A.mulVec x i = 0) ↔ _
  have ker : A.mulVec x = 0 ↔ x ∈ V := by
    rw [e, map_eq_zero_iff _ B.equivFun.injective, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ker.mp (funext h), fun h i => congrFun (ker.mpr h) i⟩

/-- A chain of subspaces is finite because rank separates comparable members. -/
theorem finite_steps [Finite I] (g : (I → k) →ₗ[k] F) (v : Place k F) :
    (Set.range fun z : ℤ => (mwALGN_ordGe v z).comap g).Finite := by
  let := Fintype.ofFinite I
  let W (z : ℤ) := (mwALGN_ordGe v z).comap g
  have anti : Antitone W := by
    intro i j hij u hu
    exact (show g u = 0 ∨ j ≤ v.ord (g u) from hu).imp_right (hij.trans ·)
  let rank : Set.range W → Fin (Module.finrank k (I → k) + 1) :=
    fun U => ⟨Module.finrank k U.val, Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  refine Finite.of_injective rank ?_
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ e
  have eq : Module.finrank k (W i) = Module.finrank k (W j) := congrArg Fin.val e
  apply Subtype.ext
  rcases le_total i j with h | h
  · exact (Submodule.eq_of_le_of_finrank_eq (anti h) eq.symm).symm
  · exact Submodule.eq_of_le_of_finrank_eq (anti h) eq

variable [Fintype I]

theorem local_conditions (g : (I → k) →ₗ[k] F) (nz : ∀ u, u ≠ 0 → g u ≠ 0)
    (Z : Set (Place k F)) (fin : Z.Finite) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (Y : (l : Fin N) → Fin (d l) → I → k),
      ∀ (B : Divisor k F) (den : F), ∃ l, ∀ u, u ≠ 0 →
        ((∀ i, ∑ c, Y l i c * u c = 0) ↔ ∀ v ∈ Z, 0 ≤ B v + v.ord (g u * den⁻¹)) := by
  classical
  let S (v : Z) : Set (Submodule k (I → k)) :=
    insert ⊥ (insert ⊤ (Set.range fun z : ℤ => (mwALGN_ordGe v.val z).comap g))
  have fZ : Finite Z := fin
  have fS : ∀ v : Z, Finite (S v) := fun v => ((finite_steps g v.val).insert ⊤).insert ⊥
  let T := (v : Z) → S v
  let E := Finite.equivFin T
  let U (l : Fin (Nat.card T)) : Submodule k (I → k) := ⨅ v, (E.symm l v).val
  choose d Y h using fun l => present (U l)
  refine ⟨_, d, Y, fun B den => ?_⟩
  have step (v : Z) : ∃ W : S v, ∀ u, u ≠ 0 →
      (u ∈ W.val ↔ 0 ≤ B v + v.val.ord (g u * den⁻¹)) := by
    by_cases hd : den = 0
    · by_cases hb : 0 ≤ B v
      · exact ⟨⟨⊤, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩, fun u _ => by
          simp only [Submodule.mem_top, hd, inv_zero, mul_zero, Place.ord_zero, add_zero,
            hb]⟩
      · exact ⟨⟨⊥, Set.mem_insert _ _⟩, fun u hu => by
          simp only [Submodule.mem_bot, hu, hd, inv_zero, mul_zero, Place.ord_zero, add_zero,
            hb]⟩
    · let z := v.val.ord den - B v
      refine ⟨⟨(mwALGN_ordGe v.val z).comap g, Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨z, rfl⟩)⟩, fun u hu => ?_⟩
      rw [Submodule.mem_comap, mwALGN_mem_ordGe_iff, or_iff_right (nz u hu),
        v.val.ord_mul (nz u hu) (inv_ne_zero hd), Place.ord_inv]
      unfold z
      omega
  choose W hw using step
  refine ⟨E W, fun u hu => ?_⟩
  rw [h]
  simp only [U, E.symm_apply_apply, Submodule.mem_iInf, hw _ u hu, Subtype.forall]

end FiniteConditions

abbrev Col (n m : ℕ) := Fin n × Fin (m + 1)

def numerator (j : F) (b : Fin n → F) (m : ℕ) : (Col n m → k) →ₗ[k] F :=
  Fintype.linearCombination k fun p : Col n m => j ^ p.2.val * b p.1

theorem numerator_eq (b : Fin n → F) (u : Col n m → k) :
    numerator j b m u = ∑ i, aeval j
      (∑ d : Fin (m + 1), C (u (i, d)) * X ^ d.val) * b i := by
  simp only [numerator, Fintype.linearCombination_apply, Fintype.sum_prod_type, map_sum,
    map_mul, aeval_C, map_pow, aeval_X, Finset.sum_mul, Algebra.smul_def, mul_assoc]

def Independent (j : F) (b : Fin n → F) (k : Type*) [Field k] [Algebra k F] : Prop :=
  ∀ p : Fin n → Polynomial k, (∑ i, aeval j (p i) * b i) = 0 → ∀ i, p i = 0

theorem numerator_ne_zero {b : Fin n → F} (ind : Independent j b k)
    (u : Col n m → k) (hu : u ≠ 0) : numerator j b m u ≠ 0 := by
  rw [numerator_eq]
  intro h
  apply hu
  funext p
  have e := congrArg (fun q : Polynomial k => q.coeff p.2.val) (ind _ h p.1)
  simpa only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true, coeff_zero, Pi.zero_apply] using e

section Local

variable {v : Place k F} {x y : F} {c d : k} {z : ℤ}

def Jet (v : Place k F) (z : ℤ) (x : F) (c : k) :=
  x - algebraMap k F c ∈ mwALGN_ordGe v z

theorem Jet.residue (h : Jet v 1 x c) :
    x = algebraMap k F c ∨ 0 < v.ord (x - algebraMap k F c) := by
  rw [Jet, mwALGN_mem_ordGe_iff, sub_eq_zero] at h
  exact h

theorem Jet.unique (h : Jet v 1 x c) (h' : Jet v 1 x d) : c = d := by
  have e := (mwALGN_ordGe v 1).sub_mem h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, mwALGN_mem_ordGe_iff, Place.ord_algebraMap] at e
  exact sub_eq_zero.mp ((_root_.map_eq_zero _).mp (e.resolve_right (by decide)))

theorem Jet.order_zero (h : Jet v 1 x c) (hc : c ≠ 0)
    (hx : x ∈ v.toValuationSubring) : v.ord x = 0 := by
  apply le_antisymm _ (v.ord_nonneg_of_mem hx)
  exact le_of_not_gt fun hp => hc (h.unique (by
    unfold Jet
    rw [map_zero, sub_zero]
    exact Or.inr hp))

theorem Jet.add (h : Jet v z x c) (h' : Jet v z y d) : Jet v z (x + y) (c + d) := by
  unfold Jet
  rw [map_add, add_sub_add_comm]
  exact add_mem h h'

theorem Jet.mul (h : Jet v z x c) (h' : Jet v z y d)
    (hy : y ∈ v.toValuationSubring) : Jet v z (x * y) (c * d) := by
  have absorb {u t : F} (hu : u ∈ mwALGN_ordGe v z) (ht : t ∈ v.toValuationSubring) :
      u * t ∈ mwALGN_ordGe v z := by
    rcases eq_or_ne t 0 with rfl | nt
    · rw [mul_zero]; exact zero_mem _
    rcases (mwALGN_mem_ordGe_iff v z _).mp hu with rfl | le
    · rw [zero_mul]; exact zero_mem _
    rcases eq_or_ne u 0 with rfl | nu
    · rw [zero_mul]; exact zero_mem _
    exact Or.inr ((le_add_of_le_of_nonneg le (v.ord_nonneg_of_mem ht)).trans_eq
      (v.ord_mul nu nt).symm)
  unfold Jet
  rw [map_mul, show x * y - algebraMap k F c * algebraMap k F d =
      (x - algebraMap k F c) * y + (y - algebraMap k F d) * algebraMap k F c by ring]
  exact add_mem (absorb h hy) (absorb h' (v.algebraMap_mem' _))

theorem Jet.sum {ι : Type*} [Fintype ι] {X : ι → F} {C : ι → k}
    (h : ∀ i, Jet v z (X i) (C i)) : Jet v z (∑ i, X i) (∑ i, C i) := by
  unfold Jet
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => h i

theorem Jet.const (v : Place k F) (z : ℤ) (c : k) : Jet v z (algebraMap k F c) c :=
  by unfold Jet; rw [sub_self]; exact zero_mem _

theorem Jet.eval (h : Jet v z x c) (hx : x ∈ v.toValuationSubring) (p : Polynomial k) :
    Jet v z (aeval x p) (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, eval_add]; exact hf.add hg
  | monomial i a =>
    rw [aeval_monomial, eval_monomial]
    induction i with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, mul_one]
      exact Jet.const _ _ _
    | succ i ih =>
      rw [pow_succ x, pow_succ c, ← mul_assoc, ← mul_assoc]
      exact ih.mul h hx

theorem specialize {L : F} (jx : Jet v 1 j c) (ly : Jet v 1 L d)
    (hj : j ∈ v.toValuationSubring) (hl : L ∈ v.toValuationSubring)
    (p : Polynomial (Polynomial K))
    (eq : p.eval₂ ((aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K k))) L = 0) :
    p.eval₂ (eval₂RingHom (algebraMap K k) c) d = 0 := by
  let α := (aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K k))
  let β := eval₂RingHom (algebraMap K k) c
  have ev (q : Polynomial (Polynomial K)) :
      Jet v 1 (q.eval₂ α L) (q.eval₂ β d) := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [eval₂_add, eval₂_add]; exact hf.add hg
    | monomial i a =>
      rw [eval₂_monomial, eval₂_monomial]
      induction i with
      | zero =>
        rw [pow_zero, pow_zero, mul_one, mul_one]
        exact (show Jet v 1 (aeval j (a.map (algebraMap K k))) (a.eval₂ (algebraMap K k) c)
          by rw [← eval_map]; exact jx.eval hj _)
      | succ i ih =>
        rw [pow_succ L, pow_succ d, ← mul_assoc, ← mul_assoc]
        exact ih.mul ly hl
  apply (ev p).unique
  change Jet v 1 (p.eval₂ ((aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K k))) L) 0
  rw [eq, ← map_zero (algebraMap k F)]
  exact Jet.const _ _ _

end Local

def rootsPoly (x : Fin r → k) := ∏ i, (X - C (x i))

theorem roots_monic (x : Fin r → k) : (rootsPoly x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem roots_degree (x : Fin r → k) : (rootsPoly x).natDegree = r := by
  rw [rootsPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

theorem eval_roots (x : Fin r → k) (j : F) :
    aeval j (rootsPoly x) = ∏ t, (j - algebraMap k F (x t)) := by
  simp only [rootsPoly, map_prod, map_sub, aeval_X, aeval_C]

theorem ev_ne (hj : Transcendental k j) {p : Polynomial k} (h : p ≠ 0) : aeval j p ≠ 0 :=
  fun e => hj ⟨p, h, e⟩

theorem nonzero_of_order {x : F} {v : Place k F} (h : 0 < v.ord x) : x ≠ 0 := by
  rintro rfl
  rw [Place.ord_zero] at h
  exact lt_irrefl _ h

def points (p : Fin r → Place k F) : Divisor k F := ∑ i, Finsupp.single (p i) 1

theorem product_order (x : F) (p : Fin r → Place k F) (u : Fin r → k)
    (pos : ∀ i, 0 < (p i).ord (x - algebraMap k F (u i))) (v : Place k F) :
    v.ord (aeval x (rootsPoly u)) = ∑ i, v.ord (x - algebraMap k F (u i)) := by
  rw [eval_roots]
  exact ord_prod v _ _ fun i _ => nonzero_of_order (pos i)

theorem covers (x : F) (p : Fin r → Place k F) (u : Fin r → k)
    (pos : ∀ i, 0 < (p i).ord (x - algebraMap k F (u i))) {v : Place k F}
    (mem : x ∈ v.toValuationSubring) :
    points p v ≤ v.ord (aeval x (rootsPoly u)) := by
  classical
  rw [product_order x p u pos, points, sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finsupp.single_apply]
  split
  · next e => subst v; exact pos i
  · exact v.ord_nonneg_of_mem (sub_mem mem (v.algebraMap_mem' _))

theorem enumerate (D : Divisor k F) (eff : ∀ v, 0 ≤ D v)
    (deg : ∀ v : Place k F, v.deg ≠ 0) (P : Place k F → Prop) :
    ∃ (r : ℕ) (p : Fin r → Place k F), (r : ℤ) ≤ degree D ∧ (∀ i, P (p i)) ∧
      ∀ v, (P v → points p v = D v) ∧ (¬P v → points p v = 0) := by
  classical
  let S := D.support.filter P
  let count := fun v => (D v).toNat
  obtain ⟨p, hp, e⟩ := exists_fin_sum_eq_sum_nsmul S count
    (fun v => (Finsupp.single v 1 : Divisor k F)) _ rfl
  refine ⟨_, p, ?_, fun i => (Finset.mem_filter.mp (hp i)).2, fun v => ?_⟩
  · rw [Nat.cast_sum]
    change _ ≤ ∑ v ∈ D.support, D v * (v.deg : ℤ)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (count v : ℤ))
      (Finset.filter_subset P D.support) (fun _ _ _ => Int.natCast_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun v _ => ?_
    rw [show (count v : ℤ) = D v from Int.toNat_of_nonneg (eff v)]
    exact le_mul_of_one_le_right (eff v) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (deg v))
  · rw [points, e, sum_apply]
    simp only [_root_.smul_apply, Finsupp.single_apply, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, S, Finset.mem_filter, Finsupp.mem_support_iff, count,
      Int.toNat_of_nonneg (eff v)]
    constructor
    · intro hv
      split
      · rfl
      · next h => exact (not_ne_iff.mp (fun hn => h ⟨hn, hv⟩)).symm
    · intro hv
      exact ite_eq_right fun h => hv h.2

def form (j : F) (b : Fin n → F) (t : k) : F :=
  j + ∑ i, algebraMap k F (t ^ (i.val + 1)) * b i

def value (c : k) (u : Fin n → k) (t : k) := c + ∑ i, t ^ (i.val + 1) * u i

theorem parameters [CharZero k] (hj : Transcendental k j) (b : Fin n → F)
    (a : ℕ) (K : Type*) [Field K] [Algebra K k] :
    ∃ θ : Fin a → K, Function.Injective θ ∧
      ∀ s c, form j b (algebraMap K k (θ s)) ≠ algebraMap k F c := by
  classical
  have : CharZero K := (RingHom.charZero_iff (algebraMap K k).injective).mpr inferInstance
  let θ : Fin (n + a) → K := fun i => i.val
  have inj : Function.Injective θ := fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  let W := LinearMap.range (Algebra.linearMap k F)
  let good (i : Fin (n + a)) := form j b (algebraMap K k (θ i)) ∉ W
  have bound : (Finset.univ.filter fun i => ¬good i).card ≤ n := by
    by_contra! many
    obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ _ from many)
    let e := (S.equivFinOfCardEq size).symm
    let t := fun i => algebraMap K k (θ (e i))
    let z : Fin (n + 1) → F := Fin.cons j b
    have inW (i) : (∑ l, t i ^ l.val • z l) ∈ W := by
      have h := not_not.mp ((Finset.mem_filter.mp (sub (e i).property)).2)
      simpa only [Fin.sum_univ_succ, z, t, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
        Fin.val_succ, pow_zero, Algebra.smul_def, map_one, one_mul, form] using h
    have h := mwALGN_mem_of_forall_sum_pow_smul_mem W z t
      ((algebraMap K k).injective.comp (inj.comp (Subtype.val_injective.comp e.injective))) inW 0
    obtain ⟨c, hc⟩ := h
    have eq : algebraMap k F c = j := by
      simpa only [Algebra.linearMap_apply, z, Fin.cons_zero] using hc
    apply hj
    rw [← eq]
    exact isAlgebraic_algebraMap c
  have size : a ≤ (Finset.univ.filter good).card := by
    have e := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + a)))) (p := good)
    rw [Finset.card_univ, Fintype.card_fin] at e
    omega
  obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq size
  let e := (S.equivFinOfCardEq card).symm
  exact ⟨fun i => θ (e i), inj.comp (Subtype.val_injective.comp e.injective),
    fun i c h => (Finset.mem_filter.mp (sub (e i).property)).2 ⟨c, h.symm⟩⟩

structure Chart (j : F) (β : Fin n → F) (δ : Polynomial k) : Prop where
  regular : ∀ i, IsIntegral (Algebra.adjoin k ({j} : Set F)) (β i)
  clear : ∀ x : F, IsIntegral (Algebra.adjoin k ({j} : Set F)) x →
    ∃ p : Fin n → Polynomial k, aeval j δ * x = ∑ i, aeval j (p i) * β i

structure Sample (j : F) (β : Fin n → F) (v : Place k F) where
  c : k
  u : Fin n → k
  finite : j ∈ v.toValuationSubring
  base : 0 < v.ord (j - algebraMap k F c)
  entries : ∀ i, Jet v 1 (β i) (u i)

variable {β : Fin n → F} {δ : Polynomial k} {v : Place k F}

theorem Sample.jet (C : Chart j β δ) (x : Sample j β v) (t : k) :
    Jet v 1 (form j β t) (value x.c x.u t) :=
  Jet.add (show Jet v 1 j x.c from Or.inr x.base) (Jet.sum fun i =>
    (Jet.const v 1 _).mul (x.entries i)
      (v.mem_toValuationSubring_of_isIntegral_adjoin x.finite (C.regular i)))

theorem Chart.jet (C : Chart j β δ) (p : Fin n → Polynomial k) (x : Sample j β v) {z : ℤ}
    (hj : Jet v z j x.c) (hβ : ∀ i, Jet v z (β i) (x.u i)) :
    Jet v z (∑ i, aeval j (p i) * β i) (∑ i, (p i).eval x.c * x.u i) :=
  Jet.sum fun i => (hj.eval x.finite _).mul (hβ i)
    (v.mem_toValuationSubring_of_isIntegral_adjoin x.finite (C.regular i))

theorem separate [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]
    (hj : Transcendental k j) (C : Chart j β δ) (nz : aeval j δ ≠ 0)
    (p : Fin r → Place k F) (y : ∀ t, Sample j β (p t))
    (x : Sample j β v) (unit : v.ord (aeval j δ) = 0)
    (units : ∀ t, (p t).ord (aeval j δ) = 0)
    (θ : Fin a → k) (inj : Function.Injective θ) (size : n * (r + 1) < a) :
    ∃ s, v.ord (aeval (form j β (θ s))
      (rootsPoly (fun t => value (y t).c (y t).u (θ s)))) = points p v := by
  classical
  obtain ⟨π, integral, simple, away⟩ :=
    Place.exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero j hj
      (insert v (Finset.univ.image p)) v (Finset.mem_insert_self _ _) (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact x.finite
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
        exact (y t).finite)
  obtain ⟨q, hq⟩ := C.clear π integral
  have nπ : π ≠ 0 := nonzero_of_order (v := v) (by rw [simple]; exact one_pos)
  have one : v.ord (∑ i, aeval j (q i) * β i) = 1 := by
    rw [← hq, v.ord_mul nz nπ, unit, simple, zero_add]
  have vanish : (∑ i, (q i).eval x.c * x.u i) = 0 := by
    apply (C.jet q x (z := 1) (Or.inr x.base) x.entries).unique
    unfold Jet
    rw [map_zero, sub_zero]
    exact Or.inr one.ge
  have tangent : v.ord (j - algebraMap k F x.c) = 1 ∨
      ∃ i, v.ord (β i - algebraMap k F (x.u i)) = 1 := by
    by_contra! bad
    have upgrade {z : F} {u : k} (h : Jet v 1 z u) (ne : v.ord (z - algebraMap k F u) ≠ 1) :
        Jet v 2 z u := by
      rcases (mwALGN_mem_ordGe_iff _ _ _).mp h with e | e
      · exact Or.inl e
      · exact Or.inr (by omega)
    have h := C.jet q x (upgrade (.inr x.base) bad.1)
      (fun i => upgrade (x.entries i) (bad.2 i))
    rw [Jet, vanish, map_zero, sub_zero, mwALGN_mem_ordGe_iff, one] at h
    have e := h.resolve_right (by decide)
    rw [e, Place.ord_zero] at one
    exact zero_ne_one one
  have distinct (t) (ne : p t ≠ v) : (y t).c ≠ x.c ∨ (y t).u ≠ x.u := by
    by_contra! same
    have h := C.jet q (y t) (z := 1) (Or.inr (y t).base) (y t).entries
    rw [Jet, same.1, same.2, vanish, map_zero, sub_zero, mwALGN_mem_ordGe_iff, ← hq,
      (p t).ord_mul nz nπ, units t, away _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p
      (Finset.mem_univ t))) ne, zero_add] at h
    exact mul_ne_zero nz nπ (h.resolve_right (by decide))
  obtain ⟨s, first, others⟩ := Place.exists_uniformizing_separating_form v β x.c x.base x.u
    (fun i => (x.entries i).residue) tangent p (fun t => (y t).c) (fun t => (y t).u)
    distinct θ inj size
  refine ⟨s, ?_⟩
  have mem : form j β (θ s) ∈ v.toValuationSubring :=
    add_mem x.finite (sum_mem fun i _ => mul_mem (v.algebraMap_mem' _)
      (v.mem_toValuationSubring_of_isIntegral_adjoin x.finite (C.regular i)))
  have each (t) : v.ord (form j β (θ s) - algebraMap k F (value (y t).c (y t).u (θ s))) =
      (Finsupp.single (p t) (1 : ℤ) : Divisor k F) v := by
    rw [Finsupp.single_apply]
    by_cases h : p t = v
    · rw [ite_eq_left h.symm]
      have eq : Jet v 1 (form j β (θ s)) (value (y t).c (y t).u (θ s)) := by
        rw [← h]
        exact (y t).jet C (θ s)
      rw [eq.unique (x.jet C (θ s))]
      exact first
    · rw [ite_eq_right (Ne.symm h)]
      let l := value (y t).c (y t).u (θ s)
      refine Jet.order_zero (c := value x.c x.u (θ s) - l) ?_
        (sub_ne_zero.mpr (Ne.symm (others t h))) (sub_mem mem (v.algebraMap_mem' _))
      unfold Jet
      rw [map_sub, show form j β (θ s) - algebraMap k F l -
          (algebraMap k F (value x.c x.u (θ s)) - algebraMap k F l) =
          form j β (θ s) - algebraMap k F (value x.c x.u (θ s)) by ring]
      exact x.jet C _
  have nonzero (i) : form j β (θ s) - algebraMap k F (value (y i).c (y i).u (θ s)) ≠ 0 := by
    intro eq
    have jet := x.jet C (θ s)
    have e := jet.unique (d := value (y i).c (y i).u (θ s))
      (by unfold Jet; rw [eq]; exact zero_mem _)
    exact nonzero_of_order (v := v) (lt_of_lt_of_eq one_pos first.symm) (by
      change form j β (θ s) - algebraMap k F (value x.c x.u (θ s)) = 0
      rw [e, eq])
  rw [eval_roots, ord_prod v _ _ (fun i _ => nonzero i), points, sum_apply]
  exact Finset.sum_congr rfl fun i _ => each i

section Products

def combine (j : F) (b : Fin n → F) (p : Fin n → Polynomial k) :=
  ∑ i, aeval j (p i) * b i

theorem scale (j : F) (b : Fin n → F) (p : Fin n → Polynomial k) (s : Polynomial k) :
    combine j b (fun i => s * p i) = aeval j s * combine j b p := by
  simp only [combine, map_mul, Finset.mul_sum, mul_assoc]

theorem regular_sum (x : j ∈ v.toValuationSubring) (p : Fin n → Polynomial k)
    (b : Fin n → F) (mem : ∀ i, b i ∈ v.toValuationSubring) :
    combine j b p ∈ v.toValuationSubring :=
  sum_mem fun i _ => mul_mem (aeval_mem v x _) (mem i)

variable {d q : Polynomial k} {b : Fin n → F} {S : Polynomial k}

theorem coordinates [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]
    (hj : Transcendental k j) (ind : Independent j b k)
    (C : Chart j (fun i => aeval j d * b i) δ) (hd : d ≠ 0)
    (cop : IsCoprime S δ) (nz : S ≠ 0) (E : Fin n → Polynomial k)
    (reg : ∀ v : Place k F, j ∈ v.toValuationSubring →
      aeval j d * (combine j b E / aeval j S) ∈ v.toValuationSubring) :
    ∀ i, S ∣ E i := by
  obtain ⟨p, eq⟩ := C.clear _ (isIntegral_adjoin_of_forall_mem_toValuationSubring j j _ reg)
  have e : aeval j δ * (combine j b E / aeval j S) = combine j b p := by
    apply mul_left_cancel₀ (ev_ne hj hd)
    rw [mul_left_comm, eq]
    unfold combine
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have vanish : combine j b (fun i => δ * E i - S * p i) = 0 := by
    simp only [combine, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ i, aeval j (δ * E i) * b i) = _ from scale j b E δ,
      show (∑ i, aeval j (S * p i) * b i) = _ from scale j b p S,
      ← e, mul_left_comm (aeval j S), mul_div_cancel₀ _ (ev_ne hj nz), sub_self]
  intro i
  exact cop.dvd_of_dvd_mul_left ⟨p i, sub_eq_zero.mp (ind _ vanish i)⟩

theorem factor_unit (mem : j ∈ v.toValuationSubring)
    (hz : v.ord (aeval j (δ * d * q)) = 0)
    (nδ : aeval j δ ≠ 0) (nd : aeval j d ≠ 0) (nq : aeval j q ≠ 0) :
    v.ord (aeval j δ) = 0 ∧ v.ord (aeval j d) = 0 ∧ v.ord (aeval j q) = 0 := by
  rw [map_mul, map_mul, v.ord_mul (mul_ne_zero nδ nd) nq, v.ord_mul nδ nd] at hz
  have h (p : Polynomial k) := v.ord_nonneg_of_mem (aeval_mem v mem p)
  have hδ := h δ
  have hd := h d
  have hq := h q
  omega

theorem at_sample (x : Sample j β v) {p : Polynomial k} (nz : aeval j p ≠ 0) :
    v.ord (aeval j p) = 0 ↔ p.eval x.c ≠ 0 := by
  have e := (show Jet v 1 j x.c from Or.inr x.base).eval x.finite p
  refine ⟨fun unit h => ?_, fun h => e.order_zero h (aeval_mem v x.finite _)⟩
  rw [Jet, h, map_zero, sub_zero, mwALGN_mem_ordGe_iff, unit] at e
  exact nz (e.resolve_right (by decide))

theorem avoids (hj : Transcendental k j) (p : Fin r → Place k F)
    (y : ∀ t, Sample j β (p t)) (x : Sample j β v)
    (unit : v.ord (aeval j δ) = 0) (nd : δ ≠ 0)
    (bad : ∀ t, 0 < (p t).ord (aeval j δ)) :
    v.ord (aeval j (rootsPoly fun t => (y t).c)) = 0 := by
  rw [product_order j p _ (fun t => (y t).base)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have diff : x.c ≠ (y i).c := fun e => (bad i).ne
    ((at_sample (y i) (ev_ne hj nd)).mpr (e ▸ (at_sample x (ev_ne hj nd)).mp unit)).symm
  have e := (at_sample x (ev_ne hj (X_sub_C_ne_zero (y i).c))).mpr
    (by rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr diff)
  rwa [map_sub, aeval_X, aeval_C] at e

theorem order_div (v : Place k F) {x : F} (nx : x ≠ 0) {y : F} (ny : y ≠ 0) :
    v.ord (x * y⁻¹) = v.ord x - v.ord y := by
  rw [v.ord_mul nx (inv_ne_zero ny), v.ord_inv, sub_eq_add_neg]

theorem denominator (hj : Transcendental k j) (v : Place k F)
    {S T q : Polynomial k} (hS : S ≠ 0) (hT : T ≠ 0) (hq : q ≠ 0) {G : F} (ng : G ≠ 0) :
    v.ord (G * (aeval j (S * T * q))⁻¹) =
      v.ord G - (v.ord (aeval j S) + v.ord (aeval j T) + v.ord (aeval j q)) := by
  rw [order_div v ng (ev_ne hj (mul_ne_zero (mul_ne_zero hS hT) hq)), map_mul, map_mul,
    v.ord_mul (mul_ne_zero (ev_ne hj hS) (ev_ne hj hT)) (ev_ne hj hq),
    v.ord_mul (ev_ne hj hS) (ev_ne hj hT)]

theorem from_bounds [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]
    (hj : Transcendental k j) (ind : Independent j b k)
    (C : Chart j (fun i => aeval j d * b i) δ) (hd : d ≠ 0)
    (hS : S ≠ 0) (cop : IsCoprime S δ) {T : Polynomial k} (hT : T ≠ 0) (hq : q ≠ 0)
    {N G : F} (nN : N ≠ 0) (nG : G ≠ 0) {E : Fin n → Polynomial k}
    (expansion : N * G = combine j b E)
    (B : Divisor k F)
    (bound : ∀ v : Place k F, j ∈ v.toValuationSubring →
      B v ≤ v.ord N + v.ord (aeval j T))
    (ord : ∀ v, 0 ≤ B v + v.ord (G * (aeval j (S * T * q))⁻¹)) :
    ∀ i, S ∣ E i := by
  apply coordinates hj ind C hd cop hS
  intro v mem
  refine mul_mem (aeval_mem v mem _) (v.mem_toValuationSubring_of_ord_nonneg ?_)
  rw [← expansion, div_eq_mul_inv, order_div v (mul_ne_zero nN nG) (ev_ne hj hS),
    v.ord_mul nN nG]
  have e := ord v
  rw [denominator hj v hS hT hq nG] at e
  have hbound := bound v mem
  have hqord := v.ord_nonneg_of_mem (aeval_mem v mem q)
  omega

theorem to_bounds (hj : Transcendental k j)
    (C : Chart j (fun i => aeval j d * b i) δ) (hd : d ≠ 0)
    (hS : S ≠ 0) {T : Polynomial k} (hT : T ≠ 0) (hq : q ≠ 0)
    {N G : F} (nN : N ≠ 0) (nG : G ≠ 0) {E : Fin n → Polynomial k}
    (expansion : N * G = combine j b E)
    (dvd : ∀ i, S ∣ E i) (mem : j ∈ v.toValuationSubring)
    (ud : v.ord (aeval j d) = 0) (ut : v.ord (aeval j T) = 0)
    (uq : v.ord (aeval j q) = 0) :
    0 ≤ v.ord N + v.ord (G * (aeval j (S * T * q))⁻¹) := by
  have localB (i) : b i ∈ v.toValuationSubring := by
    have h := v.mem_toValuationSubring_of_isIntegral_adjoin mem (C.regular i)
    have e : (aeval j d)⁻¹ ∈ v.toValuationSubring :=
      v.mem_toValuationSubring_of_ord_nonneg (by rw [Place.ord_inv, ud, neg_zero])
    simpa only [inv_mul_cancel_left₀ (ev_ne hj hd)] using mul_mem e h
  choose p hp using dvd
  have e : N * G = aeval j S * combine j b p := by
    rw [expansion, ← scale, funext hp]
  have nz : combine j b p ≠ 0 := by
    intro vanish
    rw [vanish, mul_zero] at e
    exact mul_ne_zero nN nG e
  have ineq := v.ord_nonneg_of_mem (regular_sum mem p b localB)
  have step := congrArg v.ord e
  rw [v.ord_mul nN nG, v.ord_mul (ev_ne hj hS) nz] at step
  rw [denominator hj v hS hT hq nG, ut, uq]
  omega

end Products

section Remainders

abbrev Variables (a r : ℕ) := Fin (a + 1) × Fin (r + 1)
abbrev Row (a n r : ℕ) := Fin a × Fin n × Fin r
abbrev Operator (K : Type*) [Field K] (n : ℕ) := Matrix (Fin n) (Fin n) (Polynomial K)

def divisorPoly {R : Type*} [CommRing R] (x : Variables a r → R) :=
  X ^ r + ∑ i : Fin r, C (x (0, i.castSucc)) * X ^ i.val

theorem divisor_monic {R : Type*} [CommRing R] [Nontrivial R] (x : Variables a r → R) :
    (divisorPoly x).Monic := by
  apply monic_X_pow_add
  exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr
    fun i _ => (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt))

def moments (w : Fin r × Fin (a + 1) → k) (i : Variables a r) :=
  (rootsPoly fun t => w (t, i.1)).coeff i.2.val

theorem divisor_moments (w : Fin r × Fin (a + 1) → k) :
    divisorPoly (moments w) = rootsPoly (fun t => w (t, 0)) := by
  let f := fun t : Fin r => w (t, 0)
  have h := (roots_monic f).as_sum
  rw [roots_degree, Finset.sum_range (fun i => C ((rootsPoly f).coeff i) * X ^ i)] at h
  exact h.symm

def entry {R : Type*} [CommRing R] [Algebra K R] (M : Operator K n)
    (x : Fin (r + 1) → R) (i : Fin n) (c : Col n m) :=
  X ^ c.2.val * ∑ l : Fin (r + 1), C (x l) * ((M ^ l.val) i c.1).map (algebraMap K R)

def row (M : Fin a → Operator K n) (i : Row a n r) (c : Col n m) :
    MvPolynomial (Variables a r) K :=
  let x := fun z : Variables a r => (MvPolynomial.X z : MvPolynomial (Variables a r) K)
  (entry (M i.1) (fun l : Fin (r + 1) => x (i.1.succ, l)) i.2.1 c %ₘ
    divisorPoly x).coeff i.2.2.val

theorem evaluate_row (M : Fin a → Operator K n) (i : Row a n r) (c : Col n m)
    (w : Fin r × Fin (a + 1) → k) :
    MvPolynomial.aeval (moments w) (row M i c) =
      (entry (M i.1) (fun l : Fin (r + 1) => moments w (i.1.succ, l)) i.2.1 c %ₘ
        rootsPoly (fun t => w (t, 0))).coeff i.2.2.val := by
  let x := fun z : Variables a r => (MvPolynomial.X z : MvPolynomial (Variables a r) K)
  let f : MvPolynomial (Variables a r) K →ₐ[K] k := MvPolynomial.aeval (moments w)
  have fx (z) : f.toRingHom (x z) = moments w z := MvPolynomial.aeval_X _ _
  have e : (divisorPoly x).map f.toRingHom = rootsPoly (fun t => w (t, 0)) := by
    rw [← divisor_moments w]
    simp only [divisorPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, fx]
  change f.toRingHom ((entry (M i.1) (fun l : Fin (r + 1) => x (i.1.succ, l)) i.2.1 c
    %ₘ divisorPoly x).coeff i.2.2.val) = _
  rw [← coeff_map, map_modByMonic _ (divisor_monic x), e]
  simp only [entry, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_C, fx, Polynomial.map_map]
  have comp : f.toRingHom.comp (algebraMap K (MvPolynomial (Variables a r) K)) =
      algebraMap K k := RingHom.ext f.commutes
  rw [comp]

def output (M : Fin a → Operator K n) (w : Fin r × Fin (a + 1) → k) (u : Col n m → k)
    (s : Fin a) (i : Fin n) :=
  ∑ c, C (u c) * entry (M s) (fun l : Fin (r + 1) => moments w (s.succ, l)) i c

theorem rows (M : Fin a → Operator K n) (w : Fin r × Fin (a + 1) → k)
    (u : Col n m → k) :
    (∀ i : Row a n r, ∑ c, MvPolynomial.aeval (moments w) (row M i c) * u c = 0) ↔
      ∀ s i, rootsPoly (fun t => w (t, 0)) ∣ output M w u s i := by
  let f := fun t : Fin r => w (t, 0)
  let S := rootsPoly f
  have e (s : Fin a) (i : Fin n) (d : Fin r) :
      ∑ c, MvPolynomial.aeval (moments w) (row M (s, i, d) c) * u c =
        (output M w u s i %ₘ S).coeff d.val := by
    change _ = (modByMonicHom S (output M w u s i)).coeff d.val
    rw [output, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun c _ => ?_
    have rem (p : Polynomial k) : modByMonicHom S p = p %ₘ S := rfl
    rw [evaluate_row, rem, C_mul', smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, mul_comm]
  have small (s : Fin a) (i : Fin n) : (output M w u s i %ₘ S).degree < (r : WithBot ℕ) :=
    (degree_modByMonic_lt _ (roots_monic f)).trans_eq
      ((degree_eq_natDegree (roots_monic f).ne_zero).trans (congrArg _ (roots_degree f)))
  constructor
  · intro h s i
    rw [← modByMonic_eq_zero_iff_dvd (roots_monic f)]
    ext d
    rw [coeff_zero]
    by_cases lt : d < r
    · exact (e s i ⟨d, lt⟩).symm.trans (h _)
    · exact coeff_eq_zero_of_degree_lt ((small s i).trans_le (WithBot.coe_le_coe.mpr
        (le_of_not_gt lt)))
  · rintro h ⟨s, i, d⟩
    rw [e, show output M w u s i %ₘ S = 0 from
      (modByMonic_eq_zero_iff_dvd (roots_monic f)).mpr (h s i), coeff_zero]

theorem expansion (b : Fin n → F) {D : F} (nz : D ≠ 0) (L : F)
    (M : Fin a → Operator K n) (w : Fin r × Fin (a + 1) → k) (u : Col n m → k) (s : Fin a)
    (powers : ∀ (l : ℕ) (i : Fin n), L ^ l * (D * b i) =
      ∑ i', aeval j (((M s ^ l) i' i).map (algebraMap K k)) * (D * b i')) :
    aeval L (rootsPoly fun t => w (t, s.succ)) * numerator j b m u =
      combine j b (output M w u s) := by
  let v := fun t => w (t, s.succ)
  let p := rootsPoly v
  have poly : aeval L p = ∑ l : Fin (r + 1),
      algebraMap k F (moments w (s.succ, l)) * L ^ l.val := by
    rw [aeval_eq_sum_range' (show p.natDegree < r +
      1 by rw [roots_degree]; exact Nat.lt_succ_self _),
      Finset.sum_range]
    exact Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _
  have step (i : Fin n) (l : ℕ) :
      L ^ l * b i = ∑ t, aeval j (((M s ^ l) t i).map (algebraMap K k)) * b t := by
    apply mul_left_cancel₀ nz
    rw [mul_left_comm D, powers, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have onColumn (c : Col n m) : aeval L p * (u c • (j ^ c.2.val * b c.1)) =
      ∑ i, aeval j (C (u c) * entry (M s)
        (fun l : Fin (r + 1) => moments w (s.succ, l)) i c) * b i := by
    rw [poly, Finset.sum_mul]
    simp only [entry, map_mul, aeval_C, map_pow, aeval_X, map_sum, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, show algebraMap k F (moments w (s.succ, l)) * L ^ l.val *
        (algebraMap k F (u c) * (j ^ c.2.val * b c.1)) =
        (algebraMap k F (u c) * j ^ c.2.val * algebraMap k F (moments w (s.succ, l))) *
          (L ^ l.val * b c.1) by ring, step, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [numerator, Fintype.linearCombination_apply, Finset.mul_sum]
  simp only [combine, output, map_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => onColumn c

end Remainders

section Criteria

variable [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
  [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]

theorem criterion {b : Fin n → F} {d q : Polynomial k} (hj : Transcendental k j)
    (ind : Independent j b k) (hd : d ≠ 0) (hδ : δ ≠ 0) (hq : q ≠ 0)
    (chart : Chart j (fun i => aeval j d * b i) δ)
    (samples : ∀ v : Place k F, j ∈ v.toValuationSubring →
      Sample j (fun i => aeval j d * b i) v)
    (θ : Fin a → k) (inj : Function.Injective θ) (size : n * (r + 1) < a)
    (nc : ∀ s c, form j (fun i => aeval j d * b i) (θ s) ≠ algebraMap k F c)
    {r' : ℕ} (p : Fin r → Place k F) (p' : Fin r' → Place k F)
    (y : ∀ i, Sample j (fun i => aeval j d * b i) (p i))
    (z : ∀ i, Sample j (fun i => aeval j d * b i) (p' i))
    (good : ∀ i, (p i).ord (aeval j (δ * d * q)) = 0)
    (bad : ∀ i, 0 < (p' i).ord (aeval j (δ * d * q)))
    (B : Divisor k F) (Z : Set (Place k F))
    (upper : ∀ v : Place k F, j ∈ v.toValuationSubring → B v ≤ points p v + points p' v)
    (outside : ∀ v ∉ Z, j ∈ v.toValuationSubring ∧ v.ord (aeval j (δ * d * q)) = 0 ∧
      B v = points p v)
    {G : F} (ng : G ≠ 0) (E : Fin a → Fin n → Polynomial k)
    (expansions : ∀ s, aeval (form j (fun i => aeval j d * b i) (θ s))
      (rootsPoly fun i => value (y i).c (y i).u (θ s)) * G = combine j b (E s)) :
    let S := rootsPoly (fun i => (y i).c)
    let T := rootsPoly (fun i => (z i).c)
    let H := fun v : Place k F => 0 ≤ B v + v.ord (G * (aeval j (S * T * q))⁻¹)
    ((∀ s i, S ∣ E s i) ∧ ∀ v ∈ Z, H v) ↔ ∀ v, H v := by
  intro S T H
  let β := fun i => aeval j d * b i
  let N (s : Fin a) := aeval (form j β (θ s))
    (rootsPoly fun i => value (y i).c (y i).u (θ s))
  have nn (s) : N s ≠ 0 := by
    unfold N
    rw [eval_roots]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (nc s _)
  have units (i) := (factor_unit (y i).finite (good i)
    (ev_ne hj hδ) (ev_ne hj hd) (ev_ne hj hq)).1
  have cop : IsCoprime S δ := by
    unfold S rootsPoly
    refine IsCoprime.prod_left fun i _ => (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    exact fun h => (at_sample (y i) (ev_ne hj hδ)).mp (units i) (dvd_iff_isRoot.mp h)
  have ns : S ≠ 0 := (roots_monic _).ne_zero
  have nt : T ≠ 0 := (roots_monic _).ne_zero
  constructor
  · intro h v
    by_cases hz : v ∈ Z
    · exact h.2 v hz
    obtain ⟨mem, unit, hb⟩ := outside v hz
    obtain ⟨uδ, ud, uq⟩ := factor_unit mem unit (ev_ne hj hδ) (ev_ne hj hd) (ev_ne hj hq)
    obtain ⟨s, hs⟩ := separate hj chart (ev_ne hj hδ) p y (samples v mem) uδ units θ inj size
    have ut := avoids hj p' z (samples v mem) unit (mul_ne_zero (mul_ne_zero hδ hd) hq) bad
    unfold H
    rw [hb, ← hs]
    exact to_bounds hj chart hd ns nt hq (nn s) ng (expansions s) (h.1 s) mem ud ut uq
  · intro h
    refine ⟨fun s => from_bounds hj ind chart hd ns cop nt hq (nn s) ng (expansions s)
      B ?_ h, fun v _ => h v⟩
    intro v mem
    have localForm : form j β (θ s) ∈ v.toValuationSubring :=
      add_mem mem (sum_mem fun i _ => mul_mem (v.algebraMap_mem' _)
        (v.mem_toValuationSubring_of_isIntegral_adjoin mem (chart.regular i)))
    have pos (i) : 0 < (p i).ord
        (form j β (θ s) - algebraMap k F (value (y i).c (y i).u (θ s))) :=
      ((y i).jet chart (θ s)).residue.resolve_left (nc s _)
    exact (upper v mem).trans (add_le_add (covers _ p _ pos localForm)
      (covers j p' _ (fun i => (z i).base) mem))

end Criteria

theorem sample_exists (hj : Transcendental k j) (C : Chart j β δ)
    (rat : ∀ (v : Place k F) (x : F), j ∈ v.toValuationSubring →
      IsIntegral (Algebra.adjoin k ({j} : Set F)) x →
      ∃ c : k, x = algebraMap k F c ∨ 0 < v.ord (x - algebraMap k F c))
    (v : Place k F) (mem : j ∈ v.toValuationSubring) : Nonempty (Sample j β v) := by
  obtain ⟨c, hc⟩ := rat v j mem mwALGM_isIntegral_j
  choose u hu using fun i => rat v _ mem (C.regular i)
  have ne : j ≠ algebraMap k F c := by
    intro e
    apply hj
    rw [e]
    exact isAlgebraic_algebraMap c
  refine ⟨⟨c, u, mem, hc.resolve_left ne, ?_⟩⟩
  intro i
  rw [Jet, mwALGN_mem_ordGe_iff, sub_eq_zero]
  exact hu i

theorem exceptional (j : F) (hj : Transcendental k j)
    (fin : ∀ x : F, x ≠ 0 → {v : Place k F | x ∉ v.toValuationSubring}.Finite)
    (t : Polynomial k) (nt : t ≠ 0) (v₀ : Place k F) :
    {v : Place k F | v = v₀ ∨ j ∉ v.toValuationSubring ∨ 0 < v.ord (aeval j t)}.Finite := by
  have nj : j ≠ 0 := fun e => hj (by rw [e]; exact isAlgebraic_zero)
  refine ((Set.finite_singleton v₀).union ((fin j nj).union
    (fin _ (inv_ne_zero (ev_ne hj nt))))).subset ?_
  rintro v (h | h | h)
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr fun mem => ?_)
    have e := v.ord_nonneg_of_mem mem
    rw [Place.ord_inv] at e
    omega

def dataVector (θ : Fin a → k) (p : Fin r → Place k F) (y : ∀ i, Sample j β (p i))
    (i : Fin r × Fin (a + 1)) : k :=
  Fin.cons (α := fun _ => k) (y i.1).c (fun s => value (y i.1).c (y i.1).u (θ s)) i.2

open scoped Classical in
theorem masked (q : Polynomial K) (M : Fin a → Operator K n)
    (w : Fin r × Fin (a + 1) → k) (u : Col n m → k) :
    (∀ i : Fin (Fintype.card (Row a n r)), ∑ c, MvPolynomial.aeval (moments w)
      (if q = 0 then 0 else row M ((Fintype.equivFin (Row a n r)).symm i) c) * u c = 0) ↔
      (q ≠ 0 → ∀ s i, rootsPoly (fun t => w (t, 0)) ∣ output M w u s i) := by
  classical
  by_cases h : q = 0
  · refine iff_of_true (fun i => ?_) (fun ne => (ne h).elim)
    simp only [ite_eq_left h, map_zero, zero_mul, Finset.sum_const_zero]
  · simp only [ite_eq_right h, ← rows]
    constructor
    · intro eq _ i
      simpa only [Equiv.symm_apply_apply] using eq (Fintype.equivFin (Row a n r) i)
    · exact fun eq i => eq h _

/-- A finite family of symmetric polynomial rows and exceptional linear conditions detects
the prescribed divisor bound. -/
public theorem _root_.AlgebraicCurve.Divisor.exists_symmValue_rows_kernel_iff
    {K₀ k F : Type*} [Field K₀] [Field k] [Field F] [Algebra K₀ k] [Algebra k F]
    {j : F} (hj : Transcendental k j)
    [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F] [CharZero k]
    (hfin : ∀ x : F, x ≠ 0 → {v : Place k F | x ∉ v.toValuationSubring}.Finite)
    (hrat : ∀ (v : Place k F) (x : F), j ∈ v.toValuationSubring →
      IsIntegral (Algebra.adjoin k ({j} : Set F)) x →
      ∃ c : k, x = algebraMap k F c ∨ 0 < v.ord (x - algebraMap k F c))
    (n : ℕ) (b : Fin n → F)
    (hbli : ∀ c : Fin n → Polynomial k,
      (∑ i : Fin n, Polynomial.aeval j (c i) * b i) = 0 → ∀ i, c i = 0)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'')
    (q₀ : Polynomial K₀) (v₀ : Place k F) (g e mdeg : ℕ) :
    ∃ (Θ : Polynomial K₀) (a : ℕ) (cL₀ : Fin a → Polynomial K₀) (cL : Fin a → Fin n → Polynomial K₀)
      (χ : Fin a → Polynomial (Polynomial K₀))
      (M : ℕ) (Rm : Fin M → ℕ) (Y : (l : Fin M) → Fin (Rm l) → Fin n × Fin (mdeg + 1) → k)
      (R : Fin (g + 1) → ℕ)
      (P : (r : Fin (g + 1)) → Fin (R r) → Fin n × Fin (mdeg + 1) →
        MvPolynomial (Fin (a + 1) × Fin ((r : ℕ) + 1)) K₀),
      (∀ s, (χ s).Monic) ∧
      ∀ (D : Divisor k F), (∀ v, 0 ≤ D v) → Divisor.degree D = (g : ℤ) →
        ∃ (r : Fin (g + 1)) (l : Fin M) (pt : Fin (r : ℕ) → Place k F)
          (val : Fin (r : ℕ) × Fin (a + 1) → k)
          (r' : ℕ) (pt' : Fin r' → Place k F) (jv' : Fin r' → k),
          (∀ t, 0 ≤ (pt t).ord j ∧
            (pt t).ord (Polynomial.aeval j (Θ.map (algebraMap K₀ k))) = 0) ∧
          (∀ t', 0 < (pt' t').ord (Polynomial.aeval j (Θ.map (algebraMap K₀ k)))) ∧
          (∀ v : Place k F, 0 ≤ v.ord j → D v =
            ((∑ t, Finsupp.single (pt t) (1 : ℤ))
              + ∑ t', Finsupp.single (pt' t') (1 : ℤ) : Divisor k F) v) ∧
          (∀ t, 0 < (pt t).ord (j - algebraMap k F (val (t, 0)))) ∧
          (∀ t (s : Fin a), 0 < (pt t).ord
            ((Polynomial.aeval j ((cL₀ s).map (algebraMap K₀ k))
              + ∑ i : Fin n, Polynomial.aeval j ((cL s i).map (algebraMap K₀ k)) * b i)
              - algebraMap k F (val (t, s.succ)))) ∧
          (∀ t', 0 < (pt' t').ord (j - algebraMap k F (jv' t'))) ∧
          (∀ t (s : Fin a), Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K₀ k) (val (t,
            0)))
              (val (t, s.succ)) (χ s) = 0) ∧
          ∀ u : Fin n × Fin (mdeg + 1) → k,
            ((∀ ρ : Fin (R r), ∑ col, MvPolynomial.aeval
                  (fun ak : Fin (a + 1) × Fin ((r : ℕ) + 1) =>
                    (∏ t : Fin (r : ℕ), (Polynomial.X - Polynomial.C (val (t, ak.1)))).coeff ak.2)
                  (P r ρ col) * u col = 0) ∧
              (∀ ρ : Fin (Rm l), ∑ col, Y l ρ col * u col = 0)) ↔
            (u = 0 ∨ ∀ v : Place k F,
              0 ≤ (D - (e : ℤ) • Finsupp.single v₀ 1 : Divisor k F) v
                + v.ord ((∑ i : Fin n, Polynomial.aeval j
                      (∑ dd : Fin (mdeg + 1), Polynomial.C (u (i, dd)) * Polynomial.X ^ (dd : ℕ)) *
                        b i)
                    * (Polynomial.aeval j
                        ((∏ t : Fin (r : ℕ), (Polynomial.X - Polynomial.C (val (t, 0))))
                          * (∏ t', (Polynomial.X - Polynomial.C (jv' t')))
                          * q₀.map (algebraMap K₀ k)))⁻¹)) := by
  classical
  let φ := algebraMap K₀ k
  obtain ⟨Δ, hΔ, clear⟩ := Place.exists_gram_denominator_of_mulTable hj n b hbli hbsp d hd A hmul
  let Q := if q₀ = 0 then 1 else q₀
  let Θ := Δ * d * Q
  let d' := d.map φ
  let δ := Δ.map φ
  let q := q₀.map φ
  let H := Θ.map φ
  have nQ : Q ≠ 0 := by
    unfold Q
    split
    · exact one_ne_zero
    · assumption
  have mapNZ {p : Polynomial K₀} : p ≠ 0 → p.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr
  have nH : H ≠ 0 := mapNZ (mul_ne_zero (mul_ne_zero hΔ hd) nQ)
  let β := fun i => aeval j d' * b i
  have chart : Chart j β δ := ⟨mwALGM_isIntegral_db hj n b hbsp d hd A hmul, clear⟩
  let sample := fun v h => Classical.choice (sample_exists hj chart hrat v h)
  let a := n * (g + 1) + 1
  obtain ⟨θ, inj, nc⟩ := parameters hj β a K₀
  let t := fun s => φ (θ s)
  let L := fun s => form j β (t s)
  let c := fun (s : Fin a) (i : Fin n) => C (θ s ^ (i.val + 1))
  have normalize (s : Fin a) :
      aeval j ((X : Polynomial K₀).map φ) +
        ∑ i, aeval j ((c s i * d).map φ) * b i = L s := by
    simp only [Polynomial.map_X, aeval_X, c, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, aeval_C, map_mul,
      map_pow, mul_assoc, L, form, t, β, d']
  choose M χ mon powers kill using fun s =>
    mwALGM_exists_mulMatrix_chi hj n b hbsp d hd A hmul X (c s)
  let Z := {v : Place k F | v = v₀ ∨ j ∉ v.toValuationSubring ∨ 0 < v.ord (aeval j H)}
  obtain ⟨N, dY, Y, localRows⟩ := local_conditions (numerator j b mdeg)
    (numerator_ne_zero hbli) Z (exceptional j hj hfin H nH v₀)
  refine ⟨Θ, a, fun _ => X, fun s i => c s i * d, χ, N, dY, Y,
    fun r => Fintype.card (Row a n r.val), fun r ρ col =>
      if q₀ = 0 then 0 else row M ((Fintype.equivFin (Row a n r.val)).symm ρ) col,
    mon, ?_⟩
  intro D eff deg
  have degNZ := fun v => Place.deg_ne_zero_of_finiteDimensional_adjoin j hj v
  obtain ⟨r, p, bound, hp, count⟩ := enumerate D eff degNZ
    (fun v => 0 ≤ v.ord j ∧ v.ord (aeval j H) = 0)
  obtain ⟨r', p', _, hp', count'⟩ := enumerate D eff degNZ
    (fun v => 0 ≤ v.ord j ∧ 0 < v.ord (aeval j H))
  have size : r ≤ g := by rw [deg] at bound; exact_mod_cast bound
  let y := fun i => sample (p i) ((p i).mem_toValuationSubring_of_ord_nonneg (hp i).1)
  let z := fun i => sample (p' i) ((p' i).mem_toValuationSubring_of_ord_nonneg (hp' i).1)
  let w := dataVector t p y
  let S := rootsPoly fun i => (y i).c
  let T := rootsPoly fun i => (z i).c
  let B := D - (e : ℤ) • Finsupp.single v₀ 1
  have splitD (v : Place k F) (hv : 0 ≤ v.ord j) :
      D v = (points p + points p') v := by
    rw [add_apply]
    have nn := v.ord_nonneg_of_mem (aeval_mem v (v.mem_toValuationSubring_of_ord_nonneg hv) H)
    rcases nn.eq_or_lt with h | h
    · rw [(count v).1 ⟨hv, h.symm⟩, (count' v).2 (fun bad => bad.2.ne h), add_zero]
    · rw [(count v).2 (fun bad => h.ne bad.2.symm), (count' v).1 ⟨hv, h⟩, zero_add]
  have unchanged (v : Place k F) (hv : v ≠ v₀) : B v = D v := by
    simp only [B, sub_apply, _root_.smul_apply, Finsupp.single_apply,
      ite_eq_right hv, smul_zero, sub_zero]
  have upper (v : Place k F) (hv : j ∈ v.toValuationSubring) :
      B v ≤ points p v + points p' v := by
    rw [← add_apply, ← splitD v (v.ord_nonneg_of_mem hv)]
    unfold B
    rw [sub_apply, _root_.smul_apply, Finsupp.single_apply, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg (Int.natCast_nonneg _) (by split <;> decide))
  have outside (v : Place k F) (hv : v ∉ Z) :
      j ∈ v.toValuationSubring ∧ v.ord (aeval j H) = 0 ∧ B v = points p v := by
    have mem : j ∈ v.toValuationSubring := not_not.mp (fun h => hv (Or.inr (Or.inl h)))
    have unit := le_antisymm (le_of_not_gt fun h => hv (Or.inr (Or.inr h)))
      (v.ord_nonneg_of_mem (aeval_mem v mem H))
    exact ⟨mem, unit, (unchanged v fun h => hv (Or.inl h)).trans
      ((count v).1 ⟨v.ord_nonneg_of_mem mem, unit⟩).symm⟩
  obtain ⟨l, hl⟩ := localRows B (aeval j (S * T * q))
  have w0 (i) : w (i, 0) = (y i).c := by simp only [w, dataVector, Fin.cons_zero]
  have ws (i s) : w (i, Fin.succ s) = value (y i).c (y i).u (t s) := by
    simp only [w, dataVector, Fin.cons_succ]
  have pos (i s) : 0 < (p i).ord (L s - algebraMap k F (w (i, Fin.succ s))) := by
    rw [ws]
    exact ((y i).jet chart (t s)).residue.resolve_left (nc s _)
  refine ⟨⟨r, Nat.lt_succ_of_le size⟩, l, p, w, r', p', fun i => (z i).c, hp,
    fun i => (hp' i).2, splitD, fun i => ?_, fun i s => ?_, fun i => (z i).base, ?_, ?_⟩
  · rw [w0]; exact (y i).base
  · rw [normalize]; exact pos i s
  · intro i s
    rw [w0]
    have mem : L s ∈ (p i).toValuationSubring :=
      add_mem (y i).finite (sum_mem fun u _ => mul_mem ((p i).algebraMap_mem' _)
        ((p i).mem_toValuationSubring_of_isIntegral_adjoin (y i).finite (chart.regular u)))
    apply specialize (j := j) (L := L s) (Or.inr (y i).base) (Or.inr (pos i s))
      (y i).finite mem
    rw [← normalize]
    exact kill s
  · intro u
    by_cases hu : u = 0
    · subst u
      exact iff_of_true ⟨fun i => by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero],
        fun i => by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]⟩ (Or.inl rfl)
    rw [or_iff_right hu, ← numerator_eq (j := j) b u, hl u hu]
    have base : rootsPoly (fun i => w (i, 0)) = S := congrArg rootsPoly (funext w0)
    change ((∀ i : Fin (Fintype.card (Row a n r)), ∑ col, MvPolynomial.aeval (moments w)
      (if q₀ = 0 then 0 else row M ((Fintype.equivFin (Row a n r)).symm i) col) * u col = 0) ∧
      (∀ v ∈ Z, 0 ≤ B v + v.ord (numerator j b mdeg u * (aeval j (S * T * q))⁻¹))) ↔
      ∀ v : Place k F, 0 ≤ B v + v.ord (numerator j b mdeg u *
        (aeval j (rootsPoly (fun i => w (i, 0)) * T * q))⁻¹)
    rw [masked, base]
    by_cases hq : q₀ = 0
    · have qzero : q = 0 := by unfold q; rw [hq, Polynomial.map_zero]
      simp only [hq, ne_eq, not_true_eq_false, false_implies, true_and, qzero, mul_zero,
        map_zero, inv_zero, Place.ord_zero, add_zero]
      refine ⟨fun h v => ?_, fun h v _ => h v⟩
      by_cases h0 : v = v₀
      · exact h v (Or.inl h0)
      · rw [unchanged v h0]; exact eff v
    have hH : H = δ * d' * q := by
      simp only [H, Θ, Q, ite_eq_right hq, Polynomial.map_mul, δ, d', q]
    rw [hH] at outside
    simp only [hq, ne_eq, not_false_eq_true, true_implies]
    refine criterion hj hbli (mapNZ hd) (mapNZ hΔ) (mapNZ hq) chart sample t
      (φ.injective.comp inj) (Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.succ_le_succ size)))
      nc p p' y z (fun i => hH ▸ (hp i).2) (fun i => hH ▸ (hp' i).2) B Z upper outside
      (numerator_ne_zero hbli u hu) (output M w u) ?_
    intro s
    have power := powers s
    erw [normalize s] at power
    have eq := expansion b (ev_ne hj (mapNZ hd)) (L s) M w u s power
    simp only [ws] at eq
    exact eq

end AlgebraicCurve.Divisor.SymmetricEquations
