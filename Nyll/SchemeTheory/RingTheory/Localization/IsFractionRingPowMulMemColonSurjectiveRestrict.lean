/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.AtPrime.Basic
import StacksFrontier.RingTheory.Localization.ColonIdeal

/-!
# Principal parts at a finite collection of branches

Use localization of ideal quotients to choose a multiplier for each
branch. Normalize it to be one modulo the branch ideal and zero at the
other branches. The same multiplier clears denominators in both directions.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsFractionRing_exists_pow_mul_mem_colon_and_surjective_restrict_of_branchData

universe u v

namespace H3fColon

/-- Denominators for membership in the image of the coefficient ring. -/
def cond {B : Type u} [CommRing B] {F : Type v} [CommRing F] [Algebra B F] (y : F) : Ideal B :=
  ((LinearMap.range (Algebra.linearMap B F)).colon {y}).copy
    {b | ∃ c : B, algebraMap B F b * y = algebraMap B F c} (by
      ext b
      rw [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_colon_singleton,
        Algebra.smul_def, LinearMap.mem_range]
      exact exists_congr fun c => eq_comm)

theorem exists_eq_algebraMap_of_forall_maximal {B : Type u} [CommRing B] {F : Type v} [CommRing F]
  [Algebra B F]
    (y : F) (h : ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → ∃ b : B, b ∉ 𝔪 ∧ ∃ c : B, algebraMap B F b * y =
      algebraMap B F c) :
    ∃ c : B, y = algebraMap B F c := by
  suffices (1 : B) ∈ (cond y : Ideal B) by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by simpa only [map_one, one_mul] using hc⟩
  by_contra h1
  obtain ⟨P, hP, bound⟩ :=
    Ideal.exists_le_maximal _ (mt (Ideal.eq_top_iff_one (cond y : Ideal B)).mp h1)
  obtain ⟨s, hs, eq⟩ := h P hP
  exact hs (bound eq)

variable {B : Type u} [CommRing B]

/-- A uniform denominator follows by localizing a colon ideal. -/
private theorem clearAtPrime [IsNoetherianRing B] (P J K : Ideal B) [P.IsPrime]
    (localMem : ∀ a ∈ J, ∃ s : B, s ∉ P ∧ s * a ∈ K) :
    ¬ K.colon (J : Set B) ≤ P := by
  let R := Localization.AtPrime P
  let f := algebraMap B R
  have le : J.map f ≤ K.map f := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl R K a).mpr
      (localMem a ha)
  have h : f 1 ∈ (K.colon (J : Set B)).map f := by
    unfold f
    rw [Ideal.map_colon_of_fg P.primeCompl R K J (IsNoetherian.noetherian _),
      Submodule.colon_eq_top_iff_le.mpr le]
    exact Submodule.mem_top
  obtain ⟨s, hs, hsk⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl R _ 1).mp h
  rw [mul_one] at hsk
  exact fun hle => hs (hle hsk)

/-- If all maximal ideals over `I` equal `P`, every ideal missing `P`
contains a representative of one modulo `I`. -/
private theorem separator (P I L : Ideal B) [P.IsPrime] (iP : I ≤ P)
    (unique : ∀ M : Ideal B, M.IsMaximal → I ≤ M → M = P) (miss : ¬ L ≤ P) :
    ∃ d ∈ L, d ∉ P ∧ Ideal.Quotient.mk I d = 1 := by
  have sum : L ⊔ I = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    apply miss
    rw [← unique M hM (le_sup_right.trans hle)]
    exact le_sup_left.trans hle
  obtain ⟨d, hd, c, hc, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp sum)
  have eq : Ideal.Quotient.mk I d = 1 := by
    simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, add_zero, map_one] using
      congrArg (Ideal.Quotient.mk I) e
  refine ⟨d, hd, ?_, eq⟩
  intro hdP
  exact P.primeCompl.one_mem (e ▸ P.add_mem hdP (iP hc))

private theorem clearPower {d t : B} {I : Ideal B}
    (h : ∀ a ∈ I, d * a ∈ Ideal.span {t}) (n : ℕ) {a : B} (ha : a ∈ I ^ n) :
    t ^ n ∣ d ^ n * a := by
  have le := Ideal.pow_right_mono (Ideal.span_singleton_mul_le_iff.mpr h) n
  rw [mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at le
  exact Ideal.mem_span_singleton.mp (le (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ha))

end H3fColon

open H3fColon in
theorem _root_.IsFractionRing.exists_pow_mul_mem_colon_and_surjective_restrict_of_branchData
    {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]
    {ι : Type u} [Fintype ι]
    (𝔪 : ι → Ideal B) (h𝔪 : ∀ i, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (t : ι → B) (_ht : ∀ i, t i ∈ 𝔪 i) (ht0 : ∀ i, t i ≠ 0)
    (I : ι → Ideal B)
    (hI : ∀ i (a : B), a ∈ I i ↔ ∃ s : B, s ∉ 𝔪 i ∧ s * a ∈ Ideal.span {t i})
    (hle : ∀ i (P : Ideal B), P.IsPrime → I i ≤ P → P ≤ 𝔪 i)
    (n : ℕ) :
    (∀ (x : B) (g : F),
      (∀ 𝔭 : Ideal B, 𝔭.IsPrime → x ∉ 𝔭 → ∃ s : B, s ∉ 𝔭 ∧
        ∀ a ∈ (∏ i, I i) ^ n, ∃ b : B, g * algebraMap B F a * algebraMap B F s = algebraMap B F b) →
      ∃ k : ℕ, ∀ a ∈ (∏ i, I i) ^ n, ∃ b : B, algebraMap B F x ^ k * g * algebraMap B F a =
        algebraMap B F b) ∧
    (∀ e : ι → B, ∃ g : F, (∀ a ∈ (∏ i, I i) ^ (n + 1), ∃ b : B, g * algebraMap B F a = algebraMap
      B F b) ∧
      ∀ i, ∃ (s c : B), s ∉ 𝔪 i ∧ c ∈ I i ∧
        (g * algebraMap B F (t i) ^ (n + 1) - algebraMap B F (e i)) * algebraMap B F s = algebraMap
          B F c) ∧
    (∀ g : F, (∀ a ∈ (∏ i, I i) ^ (n + 1), ∃ b : B, g * algebraMap B F a = algebraMap B F b) →
      ((∀ i, ∃ (s c : B), s ∉ 𝔪 i ∧ c ∈ I i ∧ g * algebraMap B F (t i) ^ (n + 1) * algebraMap B F s
        = algebraMap B F c) ↔
        ∀ a ∈ (∏ i, I i) ^ n, ∃ b : B, g * algebraMap B F a = algebraMap B F b)) := by
  classical
  let φ := algebraMap B F
  let J := ∏ i, I i
  have inj : Function.Injective φ := IsFractionRing.injective B F
  have nz (i : ι) : φ (t i) ≠ 0 := (map_ne_zero_iff φ inj).mpr (ht0 i)
  have unique (i : ι) (M : Ideal B) (hM : M.IsMaximal) (le : I i ≤ M) : M = 𝔪 i :=
    hM.eq_of_le (h𝔪 i).ne_top (hle i M hM.isPrime le)
  have gen (i : ι) : t i ∈ I i := by
    have : (𝔪 i).IsPrime := (h𝔪 i).isPrime
    apply (hI i _).mpr
    exact ⟨1, (𝔪 i).primeCompl.one_mem, by rw [one_mul]; exact Ideal.mem_span_singleton_self _⟩
  have data (i : ι) : ∃ d : B, d ∉ 𝔪 i ∧ Ideal.Quotient.mk (I i) d = 1 ∧
      (∀ j, j ≠ i → d ∈ I j) ∧ d * t i ∈ J ∧
      (∀ a ∈ I i, d * a ∈ Ideal.span {t i}) := by
    let K := (Ideal.span {t i}).colon (I i : Set B)
    let L := ∏ j ∈ Finset.univ.erase i, I j
    have hp := (h𝔪 i).isPrime
    have missL : ¬ L ≤ 𝔪 i := by
      intro h
      obtain ⟨j, hj, hjm⟩ := hp.prod_le.mp h
      exact Finset.ne_of_mem_erase hj (hinj (unique j _ (h𝔪 i) hjm).symm)
    have missK : ¬ K ≤ 𝔪 i :=
      clearAtPrime _ _ _ fun a ha => (hI i a).mp ha
    have miss : ¬ K * L ≤ 𝔪 i := by
      obtain ⟨k, hk, hk'⟩ := not_le_iff_exists_mem_notMem.mp missK
      obtain ⟨l, hl, hl'⟩ := not_le_iff_exists_mem_notMem.mp missL
      exact fun h => (hp.mem_or_mem (h (Ideal.mul_mem_mul hk hl))).elim hk' hl'
    have im : I i ≤ 𝔪 i := by
      intro a ha
      obtain ⟨s, hs, hs'⟩ := (hI i a).mp ha
      exact (hp.mem_or_mem (show s * a ∈ 𝔪 i from
        ((Ideal.span_singleton_le_iff_mem _).mpr (_ht i)) hs')).resolve_left hs
    obtain ⟨d, hd, hdm, heq⟩ := separator _ _ _ im (unique i) miss
    have hdL : d ∈ L := Ideal.mul_le_right hd
    refine ⟨d, hdm, heq, fun j hj => ?_, ?_, Submodule.mem_colon.mp (Ideal.mul_le_left hd)⟩
    · exact (Ideal.prod_le_inf.trans
        (Finset.inf_le (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))) hdL
    · unfold J
      rw [← Finset.prod_erase_mul _ I (Finset.mem_univ i)]
      exact Ideal.mul_mem_mul hdL (gen i)
  choose d outside diag off scaled clears using data
  have below (i : ι) : J ≤ I i := Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
  have avoid (i : ι) (k : ℕ) : d i ^ k ∉ 𝔪 i :=
    fun h => outside i ((h𝔪 i).isPrime.mem_of_pow_mem k h)
  refine ⟨?_, ?_, ?_⟩
  · intro x g hx
    let K : Ideal B := (cond g : Ideal B).colon (↑(J ^ n) : Set B)
    have rad : x ∈ K.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hleP, hp⟩
      by_contra notin
      obtain ⟨s, hs, h⟩ := hx P hp notin
      apply hs
      apply hleP
      refine Submodule.mem_colon.mpr fun a ha => ?_
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, ?_⟩
      rw [smul_eq_mul, map_mul, ← hb]
      ac_rfl
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp rad
    refine ⟨k, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := Submodule.mem_colon.mp hk a ha
    refine ⟨b, ?_⟩
    rw [← hb, smul_eq_mul, map_mul, map_pow]
    ac_rfl
  · intro e
    let N := n + 1
    let f (i : ι) := φ (d i ^ N) / φ (t i ^ N)
    have integral (i : ι) (a : B) (ha : a ∈ J ^ N) : ∃ b, f i * φ a = φ b := by
      obtain ⟨b, hb⟩ := clearPower (clears i) N (Ideal.pow_right_mono (below i) N ha)
      refine ⟨b, ?_⟩
      unfold f
      rw [div_mul_eq_mul_div, div_eq_iff (show φ (t i ^ N) ≠ 0 by
        rw [map_pow]; exact pow_ne_zero _ (nz i)), ← map_mul, hb, mul_comm, map_mul]
    let g := ∑ j, φ (e j * d j) * f j
    have evaluate (a : B) (ha : a ∈ J ^ N) :
        ∃ b : ι → B, (∀ j, f j * φ a = φ (b j)) ∧
          g * φ a = φ (∑ j, e j * d j * b j) := by
      choose b hb using fun j => integral j a ha
      refine ⟨b, hb, ?_⟩
      unfold g
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, hb, ← map_mul]
    refine ⟨g, fun a ha => ?_, fun i => ?_⟩
    · obtain ⟨b, _, h⟩ := evaluate a ha
      exact ⟨_, h⟩
    · obtain ⟨b, hb, value⟩ := evaluate _ (Ideal.pow_mem_pow (scaled i) N)
      have main : b i = d i ^ N * d i ^ N := by
        apply inj
        have den : φ (t i ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (nz i)
        rw [← hb i, mul_pow, map_mul, map_mul φ, mul_left_comm]
        exact congrArg (φ (d i ^ N) * ·) (div_mul_cancel₀ _ den)
      refine ⟨d i ^ N, (∑ j, e j * d j * b j) - e i * d i ^ N, avoid i N, ?_, ?_⟩
      · apply Ideal.Quotient.eq.mp
        rw [map_sum, Finset.sum_eq_single i]
        · simp only [main, map_mul, map_pow, diag, one_pow, mul_one]
        · intro j _ hji
          rw [map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (off j i hji.symm),
            mul_zero, zero_mul]
        · exact fun hi => (hi (Finset.mem_univ i)).elim
      · change (g * φ (t i) ^ N - φ (e i)) * φ (d i ^ N) = φ _
        rw [map_sub, ← value, map_mul, mul_pow, map_mul, map_pow φ (t i), sub_mul]
        congr 1
        ac_rfl
  · intro g hg
    constructor
    · intro vanishes a ha
      apply exists_eq_algebraMap_of_forall_maximal
      intro M hM
      by_cases support : J ≤ M
      · obtain ⟨i, _, hi⟩ := hM.isPrime.prod_le.mp support
        have eq := unique i M hM hi
        subst M
        obtain ⟨s, c, hs, hc, eqc⟩ := vanishes i
        obtain ⟨b, hb⟩ := clearPower (clears i) n (Ideal.pow_right_mono (below i) n ha)
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (clears i c hc)
        refine ⟨d i ^ (n + 1) * s, fun h => ((h𝔪 i).isPrime.mem_or_mem h).elim
          (avoid i _) hs, b * r, ?_⟩
        apply mul_right_cancel₀ (pow_ne_zero (n + 1) (nz i))
        calc
          _ = φ (d i ^ n * a) * φ (d i) * (g * φ (t i) ^ (n + 1) * φ s) := by
            simp only [map_mul, map_pow, pow_succ]
            simp only [φ, mul_assoc, mul_left_comm, mul_comm]
          _ = φ (t i ^ n * b) * φ (t i * r) := by
            rw [eqc, hb, mul_assoc, ← map_mul φ (d i), hr]
          _ = _ := by
            simp only [map_mul, map_pow, pow_succ]
            simp only [φ, mul_assoc, mul_left_comm, mul_comm]
      · obtain ⟨y, hy, hm⟩ := not_le_iff_exists_mem_notMem.mp support
        obtain ⟨b, hb⟩ := hg (y ^ (n + 1)) (Ideal.pow_mem_pow hy _)
        refine ⟨y ^ (n + 1), fun h => hm (hM.isPrime.mem_of_pow_mem (n + 1) h), b * a, ?_⟩
        rw [map_mul, ← hb]
        simp only [mul_left_comm, mul_comm]
    · intro lower i
      obtain ⟨b, hb⟩ := lower _ (Ideal.pow_mem_pow (scaled i) n)
      refine ⟨d i ^ n, t i * b, avoid i n, Ideal.mul_mem_right _ _ (gen i), ?_⟩
      rw [map_mul, ← hb, pow_succ]
      simp only [map_pow, map_mul, mul_pow]
      simp only [mul_assoc, mul_left_comm, mul_comm]

end IsFractionRing_exists_pow_mul_mem_colon_and_surjective_restrict_of_branchData
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
