/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexEqFinrank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
import Nyll.AlgebraicCurves.Places.Orders.FinsetSumNegOrdEqFinrank
import Nyll.AlgebraicCurves.Places.Orders.FinsetSumOrdSubAlgebraMapEqFinrank

/-!
# Multiplicities of finite fibres and the fibre at infinity

The positive part of a signed order sum counts zeros. Apply this to the
translated function for a finite value, and to the inverse at infinity.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_fiber_ord_eq_finrank
attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

noncomputable section

namespace FibreOrderCount
open AlgebraicCurve Polynomial

variable {F : Type*} [Field F] [Algebra ℂ F]
variable (x : F)

/-- The finite fibre excludes poles, including when the target value is zero. -/
def fib (b : ℂ) : Set (Place ℂ F) :=
  {w : Place ℂ F | x ∈ w.toValuationSubring} ∩ {w : Place ℂ F | w.evalAt x = b}

/-- The complement of the regular locus. -/
def poles : Set (Place ℂ F) := {w : Place ℂ F | x ∈ w.toValuationSubring}ᶜ

/-- Multiplicity at a finite target. -/
noncomputable def eFin (w : Place ℂ F) (b : ℂ) : ℕ :=
  Int.toNat (Place.ord w (x - algebraMap ℂ F b))

/-- Multiplicity at infinity. -/
noncomputable def eInf (w : Place ℂ F) : ℕ :=
  Int.toNat (Place.ord w (Inv.inv x))

/-- Extension degree of the chosen rational coordinate. -/
noncomputable abbrev deg : ℕ := Module.finrank (IntermediateField.adjoin ℂ {x}) F

theorem sub_ne_zero (htr : Transcendental ℂ x) (b : ℂ) : x - algebraMap ℂ F b ≠ 0 := by
  apply _root_.sub_ne_zero.mpr
  intro constant
  apply htr
  rw [constant]
  exact isAlgebraic_algebraMap b

theorem sub_mem_of_mem_fib {w : Place ℂ F} {b : ℂ} (hw : w ∈ fib x b) :
    x - algebraMap ℂ F b ∈ w.toValuationSubring :=
  w.toValuationSubring.sub_mem hw.1 (w.algebraMap_mem' b)

private theorem inverse_positive {w : Place ℂ F} (hw : w ∈ poles x) :
    0 < w.ord x⁻¹ := by
  rw [Place.ord_inv, neg_pos]
  exact lt_of_not_ge fun h => hw (w.integral_iff_order.mpr h)

theorem inv_mem_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) : x⁻¹ ∈ w.toValuationSubring :=
  w.integral_iff_order.mpr (inverse_positive x hw).le

theorem evalAt_inv_of_mem_poles {w : Place ℂ F} (hw : w ∈ poles x) : Place.evalAt w x⁻¹ = 0 := by
  have nz : x⁻¹ ≠ 0 := by
    intro eq
    have pos := inverse_positive x hw
    rw [eq, Place.ord_zero] at pos
    exact (lt_irrefl _) pos
  exact w.evalAt_eq_zero_of_ord_pos nz (inverse_positive x hw)

/-- Restricting to the positive support allows conversion to natural multiplicities. -/
private theorem sum_multiplicities {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (positive : ∀ i ∈ s, 0 < m i) {d : ℕ} (total : ∑ i ∈ s, m i = (d : ℤ)) :
    ∑ i ∈ s, (m i).toNat = d := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, ← total]
  exact Finset.sum_congr rfl fun i hi => Int.toNat_of_nonneg (positive i hi).le

variable [IsCurveOver ℂ F]

private theorem rational (w : Place ℂ F) : w.IsRational :=
  w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w)

theorem evalAt_sub_of_mem_fib {w : Place ℂ F} {b : ℂ} (hw : w ∈ fib x b) :
    Place.evalAt w (x - algebraMap ℂ F b) = 0 := by
  rw [w.evalAt_sub_of_mem (rational w) hw.1 (w.algebraMap_mem' b),
    w.evalAt_algebraMap, hw.2, sub_self]

theorem sum_eFin (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (b : ℂ)
    (s : Finset (Place ℂ F))
    (hs : ∀ w, w ∈ s ↔ w ∈ fib x b) : ∑ w ∈ s, eFin x w b = deg x := by
  obtain ⟨T, support, total⟩ :=
    exists_finset_sum_ord_sub_algebraMap_eq_finrank_of_isAlgClosed ℂ x htr inferInstance b
  have equal : s = T := by
    ext w
    rw [hs, support]
    exact w.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos (rational w) x b
      (_root_.sub_ne_zero.mp (sub_ne_zero x htr b))
  rw [equal]
  exact sum_multiplicities T (fun w => w.ord (x - algebraMap ℂ F b))
    (fun w hw => (support w).mp hw) total

omit [IsCurveOver ℂ F] in
theorem sum_eInf (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (s : Finset (Place ℂ F))
    (hs : ∀ w, w ∈ s ↔ w ∈ poles x) : ∑ w ∈ s, eInf x w = deg x := by
  obtain ⟨T, support, total⟩ :=
    exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed ℂ x htr inferInstance
  have equal : s = T := by
    ext w
    rw [hs, support]
    change x ∉ w.toValuationSubring ↔ _
    rw [w.integral_iff_order, not_le]
  rw [equal]
  apply sum_multiplicities T (fun w => w.ord x⁻¹)
  · intro w hw
    rw [Place.ord_inv, neg_pos]
    exact (support w).mp hw
  · simpa only [Place.ord_inv] using total

end FibreOrderCount

end

section MainStatement

open AlgebraicCurve IntermediateField

namespace FibreIdentity

theorem sum_fiber_ord_eq_finrank {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F] :
    (∀ (b : ℂ) (s : Finset (Place ℂ F)),
      (∀ w : Place ℂ F, w ∈ s ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b) →
      ∑ w ∈ s, (w.ord (x - algebraMap ℂ F b)).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F)
        ∧
    (∀ s : Finset (Place ℂ F), (∀ w : Place ℂ F, w ∈ s ↔ x ∉ w.toValuationSubring) →
      ∑ w ∈ s, (w.ord x⁻¹).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F) := by
  exact ⟨FibreOrderCount.sum_eFin x htr, FibreOrderCount.sum_eInf x htr⟩

end FibreIdentity

end MainStatement

open AlgebraicCurve IntermediateField

theorem _root_.AlgebraicCurve.Place.sum_fiber_ord_eq_finrank {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F] :
    (∀ (b : ℂ) (s : Finset (Place ℂ F)),
      (∀ w : Place ℂ F, w ∈ s ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b) →
      ∑ w ∈ s, (w.ord (x - algebraMap ℂ F b)).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F)
        ∧
    (∀ s : Finset (Place ℂ F), (∀ w : Place ℂ F, w ∈ s ↔ x ∉ w.toValuationSubring) →
      ∑ w ∈ s, (w.ord x⁻¹).toNat = Module.finrank (↥(adjoin ℂ ({x} : Set F))) F) := by
  exact FibreIdentity.sum_fiber_ord_eq_finrank htr

theorem _root_.AlgebraicCurve.Place.card_fiber_eq_finrank_adjoin_of_ord_eq_one
    (F : Type*) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    {f : F} (htr : Transcendental ℂ f)
    [FiniteDimensional (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F]
    (hrat : ∀ w : Place ℂ F, w.IsRational)
    (t : ℂ)
    (hunram : ∀ w : Place ℂ F, f ∈ w.toValuationSubring → w.evalAt f = t →
      w.ord (f - algebraMap ℂ F t) = 1) :
    Nat.card {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t}
      = Module.finrank (↥(IntermediateField.adjoin ℂ ({f} : Set F))) F := by
  obtain ⟨S, support, total⟩ :=
    exists_finset_sum_ord_sub_algebraMap_eq_finrank_of_isAlgClosed ℂ f htr inferInstance t
  have fiber (P : Place ℂ F) : P ∈ S ↔ f ∈ P.toValuationSubring ∧ P.evalAt f = t :=
    (support P).trans (P.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos (hrat P) f t
      (sub_ne_zero.mp (FibreOrderCount.sub_ne_zero f htr t))).symm
  let enumeration : {P : Place ℂ F // f ∈ P.toValuationSubring ∧ P.evalAt f = t} ≃ S :=
    Equiv.subtypeEquivRight (fun P => (fiber P).symm)
  rw [Nat.card_congr enumeration, Nat.card_eq_fintype_card, Fintype.card_coe]
  have simple : ∑ P ∈ S, P.ord (f - algebraMap ℂ F t) = (S.card : ℤ) := by
    calc
      _ = ∑ _P ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun P hp =>
        hunram P ((fiber P).mp hp).1 ((fiber P).mp hp).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Int.ofNat_inj.mp (simple.symm.trans total)

end AlgebraicCurves.Places.Proofs.Place_sum_fiber_ord_eq_finrank
end ProofImplementation

attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
