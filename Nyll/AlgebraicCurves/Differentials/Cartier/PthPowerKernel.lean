/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring.RingNF
public import StacksFrontier.RingTheory.Derivation.MapPowChar
public import Nyll.SchemeTheory.FunctionFields.FrobeniusSubfield

/-!
# Frobenius coordinates and the kernel of the universal derivation
-/

@[expose] public section

open Polynomial IntermediateField
noncomputable section

namespace AlgebraicCurve.PthPower

theorem mem_of_isSeparable_of_pow_mem
    {F : Type*} [Field F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP F ℓ]
    (B : Subfield F) {x : F} (hxp : x ^ ℓ ∈ B) (hsep : IsSeparable B x) :
    x ∈ B := by
  have : CharP B ℓ := (Algebra.charP_iff B F ℓ).mpr ‹CharP F ℓ›
  suffices degree : (minpoly B x).natDegree = 1 by
    obtain ⟨a, rfl⟩ := minpoly.natDegree_eq_one_iff.mp degree
    exact a.property
  have sep : (minpoly B x).Separable := hsep
  rw [← sep.natSepDegree_eq_natDegree]
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem ℓ).mpr
  refine ⟨1, ⟨x ^ ℓ, hxp⟩, ?_⟩
  rw [pow_one]; rfl

section PthPowers
variable (F : Type*) [Field F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [CharP F ℓ]

/-- The subfield of powers of the characteristic. -/
def pthPowers : Subfield F :=
  AlgebraicCurve.frobeniusSubfield F ℓ

theorem mem_pthPowers_iff {y : F} :
    y ∈ pthPowers F ℓ ↔ ∃ g : F, g ^ ℓ = y :=
  by
    change y ∈ (frobenius F ℓ).fieldRange ↔ _
    simp only [RingHom.mem_fieldRange, frobenius_def]

theorem natCast_mem_pthPowers (n : ℕ) : ((n : F)) ∈ pthPowers F ℓ :=
  (mem_pthPowers_iff F ℓ).mpr ⟨(n : F), map_natCast (frobenius F ℓ) n⟩

end PthPowers

section Expansion
variable {F : Type*} [Field F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP F ℓ]

/-- Adjoin a single element to the subfield of powers. -/
abbrev adjoinPthPowers (t : F) :
    IntermediateField (pthPowers F ℓ) F :=
  (pthPowers F ℓ)⟮t⟯

private theorem constants_in_image {K : Type*} [Field K] [Algebra K F] [PerfectField K]
    (a : K) : algebraMap K F a ∈ pthPowers F ℓ := by
  have : CharP K ℓ := (Algebra.charP_iff K F ℓ).mpr ‹CharP F ℓ›
  obtain ⟨b, rfl⟩ := surjective_frobenius K ℓ a
  exact (mem_pthPowers_iff F ℓ).mpr ⟨_, (map_pow (algebraMap K F) b ℓ).symm⟩

theorem isSeparable_adjoinPthPowers_of_isSeparable_adjoin
    {K : Type*} [Field K] [Algebra K F] [PerfectField K]
    (t : F) (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F) :
    ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x := by
  let L := adjoinPthPowers (ℓ := ℓ) t
  let B := L.toSubfield
  have contains (a : K) : algebraMap K F a ∈ B :=
    L.algebraMap_mem ⟨algebraMap K F a, constants_in_image a⟩
  have inc : K⟮t⟯ ≤ B.toIntermediateField contains := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    exact IntermediateField.mem_adjoin_simple_self (pthPowers F ℓ) t
  let : Algebra K⟮t⟯ B := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  have : IsScalarTower K⟮t⟯ B F := IsScalarTower.of_algebraMap_eq' rfl
  exact fun x => IsSeparable.tower_top ↥B (Algebra.IsSeparable.isSeparable K⟮t⟯ x)

/-- The power of a scalar viewed in the subfield of powers. -/
def scalarPower (x : F) : pthPowers F ℓ :=
  ⟨x ^ ℓ, (mem_pthPowers_iff F ℓ).mpr ⟨x, rfl⟩⟩

theorem mem_adjoinPthPowers_of_isSeparable (t : F)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (x : F) : x ∈ (adjoinPthPowers (ℓ := ℓ) t).toSubfield :=
  mem_of_isSeparable_of_pow_mem (ℓ := ℓ) _
    ((adjoinPthPowers (ℓ := ℓ) t).algebraMap_mem (scalarPower (ℓ := ℓ) x)) (hsep x)

/-- A single monic relation provides both integrality and the bound on the power basis. -/
private theorem powerRelation (t : F) :
    ∃ P : Polynomial (pthPowers F ℓ), P.Monic ∧ P.natDegree = ℓ ∧ aeval t P = 0 := by
  refine ⟨X ^ ℓ - C (scalarPower t), monic_X_pow_sub_C _ hℓ.out.ne_zero,
    Polynomial.natDegree_X_pow_sub_C _, ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self (t ^ ℓ)

theorem isIntegral_pthPowers (t : F) :
    IsIntegral (pthPowers F ℓ) t := by
  obtain ⟨P, hm, _, ht⟩ := powerRelation (ℓ := ℓ) t
  exact ⟨P, hm, by simpa only [aeval_def] using ht⟩

theorem minpoly_pthPowers_natDegree_le (t : F) :
    (minpoly (pthPowers F ℓ) t).natDegree ≤ ℓ := by
  obtain ⟨P, hm, hd, ht⟩ := powerRelation (ℓ := ℓ) t
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ t ht) hm.ne_zero).trans hd.le

variable {K : Type*} [Field K] [Algebra K F]

theorem exists_eq_pow_of_D_eq_zero (t : F)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdt : KaehlerDifferential.D K F t ≠ 0)
    {f : F} (hdf : KaehlerDifferential.D K F f = 0) :
    ∃ g : F, f = g ^ ℓ := by
  by_contra noRoot
  have notPower (a : F) : a ^ ℓ ≠ f := fun eq => noRoot ⟨a, eq.symm⟩
  let P := pthPowers F ℓ
  let E := IntermediateField.adjoin P ({t} : Set F)
  have integral : IsIntegral P t := isIntegral_pthPowers t
  have : FiniteDimensional P E := IntermediateField.adjoin.finiteDimensional integral
  let inclusion : E →ₗ[P] F := E.val.toLinearMap
  have onto : Function.Surjective inclusion := fun y =>
    ⟨⟨y, mem_adjoinPthPowers_of_isSeparable t hsep y⟩, rfl⟩
  have : FiniteDimensional P F := Module.Finite.of_surjective inclusion onto
  have degree : Module.finrank P F = ℓ := by
    apply le_antisymm
    · have bound : Module.finrank P E ≤ ℓ := by
        change Module.finrank P P⟮t⟯ ≤ ℓ
        rw [IntermediateField.adjoin.finrank integral]
        exact minpoly_pthPowers_natDegree_le t
      exact (LinearMap.finrank_le_finrank_of_surjective onto).trans bound
    · have independent : LinearIndependent P (fun i : Fin ℓ => f ^ (i : ℕ)) :=
        AlgebraicCurve.linearIndependent_pow_over_frobenius ℓ notPower
      simpa only [Fintype.card_fin] using independent.fintype_card_le_finrank
  -- A non-power would give an expansion of t entirely in the kernel of D.
  obtain ⟨a, expansion⟩ := AlgebraicCurve.pDigits_exists_of_finrank_eq ℓ degree notPower t
  have vanishes (n : ℕ) : KaehlerDifferential.D K F (f ^ n) = 0 := by
    induction n with
    | zero => rw [pow_zero, Derivation.map_one_eq_zero]
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, hdf, ih, smul_zero, smul_zero, add_zero]
  apply hdt
  rw [expansion, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz, vanishes, Derivation.map_pow_char_eq_zero,
    smul_zero, smul_zero, add_zero]

end Expansion

end AlgebraicCurve.PthPower

end
