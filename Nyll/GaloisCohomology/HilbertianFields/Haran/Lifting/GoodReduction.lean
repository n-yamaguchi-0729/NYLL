/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Separable specialization away from finitely many parameters

The resultant of a monic polynomial and its derivative specializes correctly
even where the degree of the derivative drops.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

private theorem map_resultant_of_monic {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial S] {f : R[X]} (hf : f.Monic) (g : R[X]) (φ : R →+* S) :
    φ (f.resultant g) = (f.map φ).resultant (g.map φ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (p := g) (f := φ))
  rw [← resultant_map_map, ← hf.natDegree_map φ, hd, resultant_add_right_deg _ _ _ _ _ le_rfl,
    coeff_natDegree, (hf.map φ).leadingCoeff, one_pow, one_mul]

/-- A monic polynomial specializes to a separable polynomial exactly when
the specialization preserves the nonvanishing of its resultant with its derivative. -/
theorem separable_map_iff_resultant_ne_zero {R S : Type*} [CommRing R] [Field S]
    {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    (f.map φ).Separable ↔ φ (f.resultant (derivative f)) ≠ 0 := by
  rw [map_resultant_of_monic hf, ← derivative_map, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime (hf.map φ)]
  rfl

variable {K : Type*} [Field K] {p : K[X][X]}

/-- A generically separable monic polynomial over the affine line has at most
finitely many inseparable fibers. -/
theorem finite_bad_specializations (hm : p.Monic)
    (hs : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    {a : K | ¬(p.map (evalRingHom a)).Separable}.Finite := by
  have hr : p.resultant (derivative p) ≠ 0 :=
    ne_zero_of_map (separable_map_iff_resultant_ne_zero hm _ |>.mp hs)
  refine (finite_setOfPred_isRoot hr).subset ?_
  intro a ha
  exact Classical.byContradiction fun h ↦ ha ((separable_map_iff_resultant_ne_zero hm _).mpr h)

/-- A generically separable monic polynomial over an infinite field has a
separable specialization. -/
theorem exists_separable_specialization [Infinite K] (hm : p.Monic)
    (hs : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ a : K, (p.map (evalRingHom a)).Separable := by
  obtain ⟨a, ha⟩ := (finite_bad_specializations hm hs).exists_notMem
  exact ⟨a, Classical.byContradiction ha⟩

end HilbertianFields.Haran
