/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.RingTheory.Jacobson.HilbertNullstellensatz

/-!
# A single generator on a finite fibre

The Nullstellensatz identifies all the closed residue fields. Choose distinct
labels for the primes of the fibre and prescribe the generator modulo their
squares. Subtracting the label now gives a uniformizer at each prime. Expand
the target in these uniformizers and glue the polynomials in the parameter.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs
namespace Exists_aeval_sub_mem_smul_of_isMaximal_of_isIntegrallyClosed

open Polynomial UniqueFactorizationMonoid

universe u v

noncomputable section

namespace FibreMonogenicSol

section Local

variable {B : Type v} [CommRing B] [IsDedekindDomain B]

theorem eq_span_sup_sq (Q : Ideal B) [Q.IsPrime] (hQ0 : Q ≠ ⊥) (t : B) (ht : t ∈ Q)
    (ht2 : t ∉ Q ^ 2) : Ideal.span {t} ⊔ Q ^ 2 = Q := by
  have below : Ideal.span {t} ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr ht
  have strict : Q ^ 2 < Ideal.span {t} ⊔ Q ^ 2 :=
    lt_of_le_not_ge le_sup_right fun h =>
      ht2 (h (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)))
  simpa only [pow_one] using Ideal.eq_prime_pow_of_succ_lt_of_le hQ0 (i := 1) strict
    ((sup_le below (Ideal.pow_le_self two_ne_zero)).trans (pow_one Q).ge)

theorem pow_le_span_pow_sup (Q : Ideal B) [Q.IsPrime] (hQ0 : Q ≠ ⊥) (t : B) (ht : t ∈ Q)
    (ht2 : t ∉ Q ^ 2) (k : ℕ) : Q ^ k ≤ Ideal.span {t ^ k} ⊔ Q ^ (k + 1) := by
  let L : Ideal B := Ideal.span {t}
  have le : L ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr ht
  have gen : L + Q ^ 2 = Q := Ideal.add_eq_sup.trans (eq_span_sup_sq Q hQ0 t ht ht2)
  calc
    Q ^ k = (L + Q ^ 2) ^ k := congrArg (· ^ k) gen.symm
    _ ≤ L ^ k ⊔ Q ^ (k + 1) := by
      rw [add_pow, Ideal.sum_eq_sup]
      refine Finset.sup_le fun i hi => Ideal.mul_le_left.trans ?_
      rcases le_or_gt k i with h | h
      · exact Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right h).trans le_sup_left)
      · refine (Ideal.mul_mono_left (Ideal.pow_right_mono le i)).trans ?_
        rw [← pow_mul, ← pow_add]
        exact (Ideal.pow_le_pow_right (m := k + 1) (by omega)).trans le_sup_right
    _ = Ideal.span {t ^ k} ⊔ Q ^ (k + 1) := by rw [show L = Ideal.span {t} by rfl,
      Ideal.span_singleton_pow]

theorem exists_expansion (Q : Ideal B) [Q.IsPrime] (hQ0 : Q ≠ ⊥) (t : B) (ht : t ∈ Q)
    (ht2 : t ∉ Q ^ 2) {K : Type u} [Field K] (φ : K →+* B)
    (hres : ∀ b : B, ∃ a : K, b - φ a ∈ Q) (b : B) (k : ℕ) :
    ∃ a : ℕ → K, b - ∑ i ∈ Finset.range k, φ (a i) * t ^ i ∈ Q ^ k := by
  have digit (n : ℕ) (x : ↥(Q ^ n)) : ∃ c : K, x.val - φ c * t ^ n ∈ Q ^ (n + 1) := by
    obtain ⟨u, hu, v, hv, sum⟩ := Submodule.mem_sup.mp
      (pow_le_span_pow_sup Q hQ0 t ht ht2 n x.property)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨c, hc⟩ := hres w
    refine ⟨c, ?_⟩
    rw [← sum, add_sub_right_comm, ← sub_mul]
    exact (Q ^ (n + 1)).add_mem (by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc (Ideal.pow_mem_pow ht n)) hv
  choose digitAt hnext using digit
  let rem : ∀ n : ℕ, ↥(Q ^ n) := Nat.rec
    (motive := fun n => ↥(Q ^ n))
    ⟨b, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    (fun n x => ⟨x.val - φ (digitAt n x) * t ^ n, hnext n x⟩)
  let a := fun n => digitAt n (rem n)
  have telescopes (i) : φ (a i) * t ^ i = (rem i).val - (rem (i + 1)).val :=
    (sub_sub_cancel (rem i).val (φ (a i) * t ^ i)).symm
  refine ⟨a, ?_⟩
  simp only [telescopes]
  rw [Finset.sum_range_sub' (fun i => (rem i).val), show (rem 0).val = b from rfl,
    sub_sub_cancel]
  exact (rem k).property

end Local

section Interpolation

variable {K : Type u} [Field K] [IsAlgClosed K]
  {B : Type v} [CommRing B] [IsDedekindDomain B] [Algebra K B] [Algebra.FiniteType K B]

omit [IsDedekindDomain B] in
private theorem residue (Q : Ideal B) [Q.IsMaximal] (x : B) :
    ∃ c : K, x - algebraMap K B c ∈ Q := by
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Module.Finite K (B ⧸ Q) :=
    Stacks.HilbertNullstellensatz.module_finite_quotient_of_finiteType K B Q
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := B ⧸ Q)).surjective (Ideal.Quotient.mk Q x)
  exact ⟨c, Ideal.Quotient.eq.mp hc.symm⟩

omit [IsAlgClosed K] in
private theorem separate {a b : K} (h : a ≠ b) :
    IsCoprime (Ideal.span {X - C a} : Ideal K[X]) (Ideal.span {X - C b}) := by
  apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← C_sub,
    ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), C_1]

private theorem generator {ι : Type v} [Finite ι] (Q : ι → Ideal B)
    (nonzero : ∀ i, Q i ≠ ⊥) (maximal : ∀ i, (Q i).IsMaximal)
    (inj : Function.Injective Q) (labels : ι ↪ K) (e : ι → ℕ) :
    ∃ y : B, ∀ z : B, ∃ q : K[X], ∀ i, z - aeval y q ∈ Q i ^ e i := by
  classical
  let := Fintype.ofFinite ι
  have uniform (i) : ∃ x, x ∈ Q i ∧ x ∉ Q i ^ 2 := by
    obtain ⟨x, hx, hx'⟩ := Ideal.exists_mem_pow_notMem_pow_succ (Q i) (nonzero i)
      (maximal i).ne_top 1
    exact ⟨x, by simpa only [pow_one] using hx, hx'⟩
  choose t ht ht' using uniform
  have squares : Pairwise (Function.onFun IsCoprime fun i => Q i ^ 2) := by
    intro i j ne
    exact (Ideal.isCoprime_iff_sup_eq.mpr
      ((maximal i).coprime_of_ne (maximal j) (inj.ne ne))).pow
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal squares
    (fun i => algebraMap K B (labels i) + t i)
  let u i := y - algebraMap K B (labels i)
  have diff (i) : u i - t i ∈ Q i ^ 2 := by
    rw [show u i = y - algebraMap K B (labels i) from rfl, ← sub_add_eq_sub_sub]
    exact hy i
  have mem (i) : u i ∈ Q i := by
    simpa only [sub_add_cancel] using
      (Q i).add_mem (Ideal.pow_le_self two_ne_zero (diff i)) (ht i)
  have exactOrder (i) : u i ∉ Q i ^ 2 := fun h => ht' i (by
    simpa only [sub_sub_cancel] using (Q i ^ 2).sub_mem h (diff i))
  refine ⟨y, fun z => ?_⟩
  have approx (i) : ∃ q : K[X], z - aeval y q ∈ Q i ^ e i := by
    have : (Q i).IsMaximal := maximal i
    obtain ⟨a, ha⟩ := exists_expansion (Q i) (nonzero i) (u i) (mem i) (exactOrder i)
      (algebraMap K B) (residue (K := K) (Q i)) z (e i)
    refine ⟨∑ j ∈ Finset.range (e i), C (a j) * (X - C (labels i)) ^ j, ?_⟩
    simpa only [map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, u] using ha
  choose f hf using approx
  let L i : Ideal K[X] := Ideal.span {X - C (labels i)}
  have pair : Pairwise (Function.onFun IsCoprime fun i => L i ^ e i) :=
    fun _ _ ne => (separate (labels.injective.ne ne)).pow
  obtain ⟨q, hq⟩ := Ideal.exists_forall_sub_mem_ideal pair f
  refine ⟨q, fun i => ?_⟩
  have le : L i ≤ (Q i).comap (aeval y : K[X] →ₐ[K] B).toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change aeval y (X - C (labels i)) ∈ Q i
    rw [map_sub, aeval_X, aeval_C]
    exact mem i
  have sub : aeval y (q - f i) ∈ Q i ^ e i :=
    Ideal.le_comap_pow _ (e i) (Ideal.pow_right_mono le (e i) (hq i))
  rw [map_sub] at sub
  simpa only [sub_sub_sub_cancel_right] using (Q i ^ e i).sub_mem (hf i) sub

end Interpolation

section Main

variable {K : Type u} [Field K] [IsAlgClosed K] {B : Type v} [CommRing B] [IsDomain B]
  [IsIntegrallyClosed B] [Algebra K[X] B] [Module.Finite K[X] B] [FaithfulSMul K[X] B]

theorem main (P : Ideal K[X]) (hP : P.IsMaximal) :
    ∃ y : B, ∀ z : B, ∃ q : Polynomial K[X], z - aeval y q ∈ P • (⊤ : Submodule K[X] B) := by
  classical
  let : Algebra K B := ((algebraMap K[X] B).comp C).toAlgebra
  have : IsScalarTower K K[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : IsNoetherianRing B := IsNoetherianRing.of_finite K[X] B
  have : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral K[X] B
  have : IsDedekindRing B := {}
  have : IsDedekindDomain B := {}
  let I := P.map (algebraMap K[X] B)
  have nz : I ≠ ⊥ := by
    intro eq
    have bot := (Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective K[X] B)).mp eq
    exact Polynomial.not_isField K (Ring.isField_iff_maximal_bot.mpr (bot ▸ hP))
  let S := (normalizedFactors I).toFinset
  let e (Q : Ideal B) := (normalizedFactors I).count Q
  have prime (Q) (h : Q ∈ S) : Prime Q :=
    prime_of_normalized_factor Q (Multiset.mem_toFinset.mp h)
  have decomposition : S.inf (fun Q => Q ^ e Q) = I := by
    refine (IsDedekindDomain.inf_pow_eq_prod_of_prime S (fun Q => Q) e prime
      (fun _ _ _ _ ne => ne)).trans ?_
    unfold S e
    rw [← Finset.prod_multiset_count, Ideal.prod_normalizedFactors_eq_self nz]
  let labels : S ↪ K :=
    (Fintype.equivFin S).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  obtain ⟨y, hy⟩ := generator (fun Q : S => Q.val) (fun Q => (prime _ Q.property).ne_zero)
    (fun Q => (Ideal.isPrime_of_prime (prime _ Q.property)).isMaximal (prime _ Q.property).ne_zero)
    Subtype.val_injective labels (fun Q => e Q.val)
  refine ⟨y, fun z => ?_⟩
  obtain ⟨q, values⟩ := hy z
  refine ⟨q.map (algebraMap K K[X]), ?_⟩
  rw [aeval_map_algebraMap, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  change z - aeval y q ∈ I
  rw [← decomposition, Submodule.mem_finsetInf]
  exact fun Q hQ => values ⟨Q, hQ⟩

end Main

end FibreMonogenicSol

end

theorem _root_.AlgebraicCurve.exists_aeval_sub_mem_smul_of_isMaximal_of_isIntegrallyClosed
    (K : Type u) [Field K] [IsAlgClosed K] (B : Type v) [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [Algebra K[X] B] [Module.Finite K[X] B] [FaithfulSMul K[X] B]
    (P : Ideal K[X]) (hP : P.IsMaximal) :
    ∃ y : B, ∀ z : B, ∃ q : Polynomial K[X], z - aeval y q ∈ P • (⊤ : Submodule K[X] B) :=
  FibreMonogenicSol.main P hP
end Exists_aeval_sub_mem_smul_of_isMaximal_of_isIntegrallyClosed
end AlgebraicCurves.FunctionFields.Proofs
end ProofImplementation
