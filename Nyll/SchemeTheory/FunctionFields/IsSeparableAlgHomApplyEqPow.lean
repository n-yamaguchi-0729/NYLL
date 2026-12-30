/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Descending separability along Frobenius on a rational parameter -/

open Polynomial
open scoped IntermediateField

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- When the fixed-point polynomial splits over the base, its roots in any
extension are already base scalars. -/
public theorem Polynomial.exists_scalar_of_fixed_power {n : ℕ} (hn : 1 < n)
    (split : ((X ^ n - X : K[X]).map (algebraMap K K)).Splits)
    (x : F) (hx : x ^ n = x) : ∃ c : K, algebraMap K F c = x := by
  have root : x ∈ (X ^ n - X : K[X]).rootSet F := by
    rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero hn)]
    rw [map_sub, aeval_X_pow, aeval_X, hx, sub_self]
  rw [← split.image_rootSet (Algebra.ofId K F)] at root
  obtain ⟨c, -, hc⟩ := root
  exact ⟨c, hc⟩

/-- A rational fraction invariant under a coefficient endomorphism has
invariant numerator and denominator in its normalized presentation. -/
private theorem fixedFraction (τ : K →+* K) (u : RatFunc K)
    (hu : u = algebraMap K[X] (RatFunc K) (u.num.map τ) /
      algebraMap K[X] (RatFunc K) (u.denom.map τ)) :
    u.num.map τ = u.num ∧ u.denom.map τ = u.denom := by
  have monic := RatFunc.monic_denom u
  have nz := (monic.map τ).ne_zero
  have den : u.denom.map τ = u.denom :=
    eq_of_monic_of_dvd_of_natDegree_le monic (monic.map τ)
      ((RatFunc.denom_dvd nz).mpr ⟨_, hu⟩) natDegree_map_le
  have cross := (RatFunc.num_mul_eq_mul_denom_iff nz).mpr hu
  rw [den] at cross
  exact ⟨mul_right_cancel₀ monic.ne_zero cross.symm, den⟩

/-- An element of the rational field has a coefficientwise Frobenius
transform. If the transform is unchanged, it comes from the fixed constants. -/
private theorem transformRational {p : ℕ} [Fact p.Prime] [CharP F p] (r : ℕ)
    (φ : F →ₐ[K] F) (t : F) (ht : Transcendental K t) (hφt : φ t = t ^ p ^ r)
    (c : K⟮t⟯) :
    ∃ d : K⟮t⟯, φ d = iterateFrobenius F p r c ∧
      (d = c → (c : F) ∈ Subfield.closure ({x : F | x ^ p ^ r = x} ∪ {t})) := by
  let : CharP K p := (Algebra.charP_iff K F p).mpr inferInstance
  let σ := iterateFrobenius F p r
  let τ := iterateFrobenius K p r
  let e := RatFunc.algEquivOfTranscendental t ht
  let u := e.symm c
  let frac (P Q : K[X]) := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  have evalFrac (P Q : K[X]) :
      (e (frac P Q) : F) = aeval t P / aeval t Q := by
    unfold frac e
    rw [map_div₀, RatFunc.algEquivOfTranscendental_algebraMap,
      RatFunc.algEquivOfTranscendental_algebraMap]
    change (K⟮t⟯).val (_ / _) = _
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
    rfl
  have present : (c : F) = aeval t u.num / aeval t u.denom := by
    rw [← evalFrac]
    exact congrArg (K⟮t⟯).val ((congrArg e (RatFunc.num_div_denom u)).trans
      (e.apply_symm_apply c)).symm
  refine ⟨e (frac (u.num.map τ) (u.denom.map τ)), ?_, ?_⟩
  · have natural : (algebraMap K F).comp τ = σ.comp (algebraMap K F) :=
      RingHom.ext fun a => map_pow (algebraMap K F) a (p ^ r)
    change φ (e (frac (u.num.map τ) (u.denom.map τ))) = σ (c : F)
    rw [evalFrac, present, map_div₀, map_div₀, ← aeval_algHom_apply,
      ← aeval_algHom_apply, map_aeval_eq_aeval_map natural, map_aeval_eq_aeval_map natural]
    rw [hφt]
    rfl
  · intro fixed
    have hu : u = frac (u.num.map τ) (u.denom.map τ) :=
      e.injective ((e.apply_symm_apply c).trans fixed.symm)
    obtain ⟨num, den⟩ := fixedFraction τ u hu
    let S := Subfield.closure ({x : F | x ^ p ^ r = x} ∪ {t})
    have descended (P : K[X]) (hP : P.map τ = P) : aeval t P ∈ S := by
      rw [aeval_eq_sum_range]
      apply Subfield.sum_mem
      intro n _
      rw [Algebra.smul_def]
      apply S.mul_mem _ (S.pow_mem (Subfield.subset_closure (Or.inr rfl)) n)
      apply Subfield.subset_closure
      left
      change algebraMap K F (P.coeff n) ^ p ^ r = algebraMap K F (P.coeff n)
      rw [← map_pow]
      apply congrArg (algebraMap K F)
      have h := congrArg (fun Q : K[X] => Q.coeff n) hP
      rw [coeff_map] at h
      exact h
    rw [present]
    exact S.div_mem (descended u.num num) (descended u.denom den)

end

/-- Lift the Frobenius image of the minimal polynomial along the given
embedding. Minimality forces the lifted polynomial to be the original one. -/
private theorem descend_minpoly
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (p r : ℕ) [Fact p.Prime] [CharP F p]
    (φ : F →ₐ[K] F) (t : F) (ht : Transcendental K t) (hφt : φ t = t ^ p ^ r)
    (g : F) (hg : φ g = g ^ p ^ r)
    (alg : IsAlgebraic K⟮t⟯ g) {B : Type*} [Field B] [Algebra B F]
    (contains : Subfield.closure ({x : F | x ^ p ^ r = x} ∪ {t}) ≤
      (algebraMap B F).fieldRange) :
    ∃ Q : B[X], Q.map (algebraMap B F) =
      (minpoly K⟮t⟯ g).map (algebraMap K⟮t⟯ F) := by
  let L := K⟮t⟯
  let σ := iterateFrobenius F p r
  let ι := algebraMap L F
  let f := φ.toRingHom.comp ι
  let m := minpoly L g
  have monic : m.Monic := minpoly.monic alg.isIntegral
  have lift : m.map (σ.comp ι) ∈ Polynomial.lifts f := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_map]
    obtain ⟨d, hd, _⟩ := transformRational r φ t ht hφt (m.coeff n)
    exact ⟨d, hd⟩
  obtain ⟨P, hP, degree, monicP⟩ := lifts_and_degree_eq_and_monic lift (monic.map _)
  have root : aeval g P = 0 := by
    apply φ.toRingHom.injective
    rw [map_zero, aeval_def, hom_eval₂, ← eval_map]
    change (P.map f).eval (φ g) = 0
    rw [hP, hg]
    change (m.map (σ.comp ι)).eval (σ g) = 0
    rw [eval_map, ← hom_eval₂]
    exact (congrArg σ (minpoly.aeval L g)).trans (map_zero σ)
  have eq : P = m :=
    eq_of_monic_of_dvd_of_natDegree_le monic monicP (minpoly.dvd L g root)
      (natDegree_le_natDegree (le_trans degree.le degree_map_le))
  rw [eq] at hP
  have down : m.map ι ∈ Polynomial.lifts (algebraMap B F) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_map]
    obtain ⟨d, hd, descent⟩ := transformRational r φ t ht hφt (m.coeff n)
    have agree := congrArg (fun Q : F[X] => Q.coeff n) hP
    simp only [coeff_map] at agree
    exact contains (descent (f.injective (hd.trans agree.symm)))
  exact (mem_lifts _).mp down

/-- The descended equation also gives algebraicity when the coordinate need
not be separating. The target field only needs to contain the coordinate and
the fixed constants. -/
public theorem IsAlgebraic.of_algHom_apply_eq_pow_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (p r : ℕ) [Fact p.Prime] [CharP F p]
    (φ : F →ₐ[K] F) (t : F) (ht : Transcendental K t) (hφt : φ t = t ^ p ^ r)
    (g : F) (hg : φ g = g ^ p ^ r) (alg : IsAlgebraic K⟮t⟯ g)
    {B : Type*} [Field B] [Algebra B F]
    (constants : ∀ x : F, x ^ p ^ r = x → x ∈ (algebraMap B F).fieldRange)
    (parameter : t ∈ (algebraMap B F).fieldRange) : IsAlgebraic B g := by
  have inc : Subfield.closure ({x : F | x ^ p ^ r = x} ∪ {t}) ≤
      (algebraMap B F).fieldRange := by
    apply Subfield.closure_le.mpr
    exact Set.union_subset (fun x hx => constants x hx) (Set.singleton_subset_iff.mpr parameter)
  obtain ⟨Q, hQ⟩ := descend_minpoly p r φ t ht hφt g hg alg inc
  refine ⟨Q, ?_, ?_⟩
  · intro zero
    have nz := ((minpoly.monic alg.isIntegral).map (algebraMap K⟮t⟯ F)).ne_zero
    exact nz (by rw [← hQ, zero, Polynomial.map_zero])
  · rw [aeval_def, ← eval_map, hQ, eval_map]
    exact minpoly.aeval K⟮t⟯ g

/-- In a separable extension, the descended minimal equation is separable. -/
public theorem IsSeparable.of_algHom_apply_eq_pow_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (p r : ℕ) [Fact p.Prime] [CharP F p] (_hr : 0 < r)
    (φ : F →ₐ[K] F) (t : F) (ht : Transcendental K t) (hφt : φ t = t ^ p ^ r)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (g : F) (hg : φ g = g ^ p ^ r) :
    IsSeparable (Subfield.closure ({c : F | c ^ p ^ r = c} ∪ {t})) g := by
  let L := K⟮t⟯
  let S := Subfield.closure ({x : F | x ^ p ^ r = x} ∪ {t})
  have sep : IsSeparable L g := Algebra.IsSeparable.isSeparable L g
  have inc : S ≤ (algebraMap S F).fieldRange := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := descend_minpoly p r φ t ht hφt g hg sep.isIntegral.isAlgebraic inc
  have sepQ : Q.Separable := by
    rw [← separable_map (algebraMap S F), hQ, separable_map]
    exact sep
  apply sepQ.of_dvd
  apply minpoly.dvd
  rw [aeval_def, ← eval_map, hQ, eval_map]
  exact minpoly.aeval L g
