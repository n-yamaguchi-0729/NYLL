/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncOrdPlaceInftyEqOrdPlaceInftyAddSumOrdPlaceOfPoint
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueNormEqNormResidue
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-!
# Principal divisors under reduction

A function with a prescribed pole detects one coefficient of the discrepancy.
On the rational line the finite points specializing to infinity are the
preimage of the projected support outside the valuation ring.
-/

@[expose] public section

namespace AlgebraicCurves.Divisors.Proofs.Divisor_mapDomain_placeReduction_eq_ord_of_retraction

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped Polynomial

namespace DeuringPrincipalDivisorReduction

section RatAlg

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The polynomial algebra structure obtained by evaluating at the chosen function. -/
@[reducible] noncomputable def polyAlg (x : F) : Algebra K[X] F :=
  (Polynomial.aeval x).toRingHom.toAlgebra

theorem faithful_polyAlg {x : F} (hx : Transcendental K x) :
    let := polyAlg (K := K) x
    FaithfulSMul K[X] F := by
  intro action
  apply (faithfulSMul_iff_algebraMap_injective K[X] F).mpr
  exact transcendental_iff_injective.mp hx

/-- Transport the scalar action through the simple intermediate field. -/
@[reducible] noncomputable def ratAlg {x : F} (hx : Transcendental K x) : Algebra (RatFunc K) F :=
  ((IntermediateField.adjoin K ({x} : Set F)).val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom).toRingHom.toAlgebra

theorem ratAlg_tower {x : F} (hx : Transcendental K x) :
    let : Algebra (RatFunc K) F := ratAlg (K := K) hx
    IsScalarTower K (RatFunc K) F := by
  intro action
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (((IntermediateField.adjoin K ({x} : Set F)).val.comp
      (RatFunc.algEquivOfTranscendental x hx).toAlgHom).commutes a).symm

theorem ratAlg_X {x : F} (hx : Transcendental K x) :
    let : Algebra (RatFunc K) F := ratAlg (K := K) hx
    algebraMap (RatFunc K) F RatFunc.X = x := by
  intro action
  exact RatFunc.algEquivOfTranscendental_X x hx

theorem ratAlg_finite {x : F} (hx : Transcendental K x)
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    let := ratAlg (K := K) hx
    FiniteDimensional (RatFunc K) F := by
  intro action
  let e := RatFunc.algEquivOfTranscendental x hx
  refine Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) ?_
  exact RingHom.ext fun y => congrArg (fun z : IntermediateField.adjoin K ({x} : Set F) =>
    (z : F)) (e.apply_symm_apply y)

end RatAlg

section RatFuncPlaces

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem X_not_mem_placeInfty [DecidableEq (RatFunc k)] :
    (RatFunc.X : RatFunc k) ∉ (placeInfty k).toValuationSubring := by
  rw [Place.integral_iff_order, ord_placeInfty_X]
  norm_num

theorem X_mem_placeOfPoint (a : k) :
    (RatFunc.X : RatFunc k) ∈ (placeOfPoint k a).toValuationSubring := by
  classical
  exact (placeOfPoint k a).integral_iff_order.mpr
    (ord_X_nonneg_of_ne_placeInfty k (placeOfPoint_ne_placeInfty k a))

variable [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [Algebra.IsIntegral (RatFunc k) L]

theorem restrict_eq_placeInfty_iff [IsAlgClosed k] [DecidableEq (RatFunc k)] (w : Place k L) :
    w.restrict (RatFunc k) = placeInfty k ↔
      algebraMap (RatFunc k) L RatFunc.X ∉ w.toValuationSubring := by
  rw [← Place.mem_restrict_iff w]
  refine ⟨fun eq => eq.symm ▸ X_not_mem_placeInfty, fun h => ?_⟩
  exact eq_placeInfty_of_ord_X_neg _ (lt_of_not_ge fun nonneg =>
    h ((w.restrict (RatFunc k)).integral_iff_order.mpr nonneg))

theorem valuation_X_sub_lt_one_of_restrict_eq_placeOfPoint (w : Place k L) (β : k)
    (h : w.restrict (RatFunc k) = placeOfPoint k β) :
    w.toValuationSubring.valuation (algebraMap (RatFunc k) L RatFunc.X - algebraMap k L β) < 1 := by
  let t := algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C β)
  have pos : 0 < w.ord (algebraMap (RatFunc k) L t) := by
    rw [Place.ord_restrict, h]
    have simple : (placeOfPoint k β).ord t = 1 := by
      unfold t
      rw [ord_placeOfPoint_algebraMap β (Polynomial.X_sub_C_ne_zero β),
        Polynomial.rootMultiplicity_X_sub_C_self, Nat.cast_one]
    rw [simple, mul_one]
    exact_mod_cast w.ramificationIndex_pos (F := RatFunc k)
  have mem := w.integral_iff_order.mpr pos.le
  have small := (ValuationSubring.valuation_lt_one_iff w.toValuationSubring
    ⟨_, mem⟩).mp ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos mem).mpr (.inr pos))
  change w.toValuationSubring.valuation (algebraMap (RatFunc k) L t) < 1 at small
  unfold t at small
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub,
    ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply] at small
  exact small

end RatFuncPlaces

section FibreE

variable {E FE : Type*} [Field E] [Field FE] [Algebra E FE]
  [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE] [Algebra.IsIntegral (RatFunc E) FE]

theorem not_exists_lt_one_iff [IsAlgClosed E] [DecidableEq (RatFunc E)]
    (A : ValuationSubring E) (P : Place E FE) :
    (¬ ∃ a : E, a ∈ A ∧
        P.toValuationSubring.valuation (algebraMap (RatFunc E) FE RatFunc.X - algebraMap E FE a) <
          1) ↔
      (P.restrict (RatFunc E) = placeInfty E ∨
        ∃ β : E, β ∉ A ∧ P.restrict (RatFunc E) = placeOfPoint E β) := by
  constructor
  · intro missing
    rcases eq_placeOfPoint_or_eq_placeInfty E (P.restrict (RatFunc E)) with ⟨b, hb⟩ | pole
    · exact .inr ⟨b, fun mem =>
        missing ⟨b, mem, valuation_X_sub_lt_one_of_restrict_eq_placeOfPoint P b hb⟩, hb⟩
    · exact .inl pole
  · rintro (pole | ⟨b, outside, atPoint⟩) ⟨a, ha, close⟩
    · apply (restrict_eq_placeInfty_iff P).mp pole
      have diff := (ValuationSubring.valuation_le_one_iff _ _).mp close.le
      simpa only [sub_add_cancel] using P.toValuationSubring.add_mem _ _ diff (P.algebraMap_mem' a)
    · have ne : a - b ≠ 0 := sub_ne_zero.mpr (fun eq => outside (eq ▸ ha))
      have bound := max_lt
        (valuation_X_sub_lt_one_of_restrict_eq_placeOfPoint P b atPoint) close
      have small := lt_of_le_of_lt (Valuation.map_sub _ _ _) bound
      rw [sub_sub_sub_cancel_left, ← map_sub, P.valuation_algebraMap_eq_one ne] at small
      exact lt_irrefl _ small

end FibreE

section PoleSum

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open Classical in
/-- The additive functional summing coefficients at poles of the function. -/
noncomputable def poleFunctional (x : F) : Divisor K F →+ ℤ :=
  Finsupp.liftAddHom fun w : Place K F => if x ∉ w.toValuationSubring then AddMonoidHom.id ℤ else 0

/-- Sum of the coefficients of the divisor at poles of the function. -/
noncomputable def poleSum (x : F) (D : Divisor K F) : ℤ := poleFunctional x D

open Classical in
theorem poleSum_eq_sum (x : F) (D : Divisor K F) :
    poleSum x D = ∑ w ∈ D.support, if x ∉ w.toValuationSubring then D w else 0 := by
  rw [poleSum, poleFunctional, Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem poleSum_sub (x : F) (D D' : Divisor K F) :
    poleSum x (D - D') = poleSum x D - poleSum x D' := by
  exact map_sub (poleFunctional x) D D'

open Classical in
theorem poleSum_mapDomain {ι : Type*} (x : F) (r : ι → Place K F) (D : ι →₀ ℤ) :
    poleSum x (Finsupp.mapDomain r D) =
      ∑ i ∈ D.support, if x ∉ (r i).toValuationSubring then D i else 0 := by
  rw [poleSum, Finsupp.mapDomain, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poleFunctional, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

theorem sum_support_ite_eq (D : Divisor K F) (p : Place K F → Prop) [DecidablePred p]
    (U : Finset (Place K F)) (hU : D.support ⊆ U) :
    (∑ w ∈ D.support, if p w then D w else 0) = ∑ w ∈ U, if p w then D w else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have sub : D.support.filter p ⊆ U.filter p := fun w hw =>
    Finset.mem_filter.mpr ⟨hU (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  refine Finset.sum_subset sub fun w hw absent => ?_
  exact Finsupp.notMem_support_iff.mp fun mem =>
    absent (Finset.mem_filter.mpr ⟨mem, (Finset.mem_filter.mp hw).2⟩)

end PoleSum

section Push

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [CharZero k]
  [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FiniteDimensional (RatFunc k) L]

theorem sum_restrict_eq_ord_norm [DecidableEq (Place k (RatFunc k))] {f : L} (hf : f ≠ 0)
    (D : Divisor k L) (hD : ∀ w, D w = w.ord f) (v : Place k (RatFunc k)) :
    (∑ w ∈ D.support, if w.restrict (RatFunc k) = v then D w else 0) =
      v.ord (Algebra.norm (RatFunc k) f) := by
  have unit (w : Place k L) : w.inertiaDeg (RatFunc k) = 1 :=
    w.inertiaDeg_eq_one_of_deg_eq_one (Place.deg_eq_one_of_isRational
      (Place.isRational_of_isAlgClosed w))
  have formula := Divisor.pushforwardNormFormula_of_finiteSeparable
    (K := k) (F := RatFunc k) (F' := L) f hf D hD v
  simpa only [Divisor.pushforward_apply, unit, Nat.cast_one, mul_one] using formula

end Push

section Core

variable {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE] [Algebra K F] [Algebra E FE]
    [Algebra K E] [Algebra F FE] [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE]

theorem algebraMap_polynomial_map
    (hX : algebraMap (RatFunc E) FE RatFunc.X = algebraMap F FE (algebraMap (RatFunc K) F
      RatFunc.X))
    (p : K[X]) :
    algebraMap (RatFunc E) FE (algebraMap E[X] (RatFunc E) (p.map (algebraMap K E))) =
      algebraMap F FE (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)) := by
  open _root_.AlgebraicCurves.Differentials.Residues.Proofs in
  exact Residue_norm_eq_norm_residue_of_retraction.DeuringNormResidue.algebraMap_polynomial_map
    hX p

variable [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    [FiniteDimensional (RatFunc K) F] [FiniteDimensional (RatFunc E) FE]

theorem core
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (hX : algebraMap (RatFunc E) FE RatFunc.X = algebraMap F FE (algebraMap (RatFunc K) F
      RatFunc.X))
    (A : ValuationSubring E) (r : Place E FE → Place K F)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (hr : ∀ (P : Place E FE) (f : F), f ∈ (r P).toValuationSubring ↔
      ∃ a : E, a ∈ A ∧
        P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE a) < 1)
    (O : ValuationSubring FE) (ρ : O →+* F)
    (hO : ∀ c : E, algebraMap E FE c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ f : F, ∃ h : algebraMap F FE f ∈ O, ρ ⟨algebraMap F FE f, h⟩ = f)
    (g : O) (hg : ρ g ≠ 0) (Dg : Divisor E FE) (hDg : ∀ P : Place E FE, Dg P = P.ord (g : FE))
    (Df : Divisor K F) (hDf : ∀ v, Df v = v.ord (ρ g)) :
    poleSum (algebraMap (RatFunc K) F RatFunc.X) (Finsupp.mapDomain r Dg) =
      poleSum (algebraMap (RatFunc K) F RatFunc.X) Df := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have nz : (g : FE) ≠ 0 := fun eq => hg ((congrArg ρ (show g = 0 from Subtype.ext eq)).trans
    (map_zero ρ))
  let π := fun P : Place E FE => P.restrict (RatFunc E)
  let T := Dg.support.image π
  let S := (T.preimage (placeOfPoint E) (placeOfPoint_injective E).injOn).filter fun b => b ∉ A
  have inS (b : E) : b ∈ S ↔ placeOfPoint E b ∈ T ∧ b ∉ A := by
    simp only [S, Finset.mem_filter, Finset.mem_preimage]
  have fibre (v : Place E (RatFunc E)) :
      v.ord (Algebra.norm (RatFunc E) (g : FE)) =
        ∑ P ∈ Dg.support, if π P = v then Dg P else 0 :=
    (sum_restrict_eq_ord_norm nz Dg hDg v).symm
  have covers (b : E) (hb : b ∉ A)
      (ne : (placeOfPoint E b).ord (Algebra.norm (RatFunc E) (g : FE)) ≠ 0) : b ∈ S := by
    rw [fibre, ← Finset.sum_filter] at ne
    obtain ⟨P, hP, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hP
    exact (inS b).mpr ⟨Finset.mem_image.mpr ⟨P, mem, eq⟩, hb⟩
  have split : poleSum (algebraMap (RatFunc K) F RatFunc.X) (Finsupp.mapDomain r Dg) =
      (placeInfty E).ord (Algebra.norm (RatFunc E) (g : FE)) +
      ∑ b ∈ S, (placeOfPoint E b).ord (Algebra.norm (RatFunc E) (g : FE)) := by
    simp only [poleSum_mapDomain, fibre]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hp => ?_
    have sum : (∑ b ∈ S, if π P = placeOfPoint E b then Dg P else 0) =
        if π P ∈ S.image (placeOfPoint E) then Dg P else 0 := by
      rw [← Finset.sum_ite_eq (S.image (placeOfPoint E)) (π P) (fun _ => Dg P),
        Finset.sum_image (placeOfPoint_injective E).injOn]
    have pole : algebraMap (RatFunc K) F RatFunc.X ∉ (r P).toValuationSubring ↔
        π P = placeInfty E ∨ π P ∈ S.image (placeOfPoint E) := by
      rw [hr, ← hX, not_exists_lt_one_iff]
      apply or_congr_right
      constructor
      · rintro ⟨b, outside, eq⟩
        exact Finset.mem_image.mpr ⟨b, (inS b).mpr
          ⟨Finset.mem_image.mpr ⟨P, hp, eq⟩, outside⟩, eq.symm⟩
      · intro h
        obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp h
        exact ⟨b, ((inS b).mp hb).2, eq.symm⟩
    rw [sum]
    by_cases inf : π P = placeInfty E
    · have miss : π P ∉ S.image (placeOfPoint E) := by
        intro h
        obtain ⟨b, _, eq⟩ := Finset.mem_image.mp h
        exact placeOfPoint_ne_placeInfty E b (eq.trans inf)
      rw [ite_eq_left (pole.mpr (.inl inf)), ite_eq_left inf, ite_eq_right miss, add_zero]
    · simp only [pole, inf, false_or, ite_false, zero_add]
  let R := O.comap (algebraMap (RatFunc E) FE)
  let reduce : R →+* F := ρ.comp (O.comapHom (algebraMap (RatFunc E) FE))
  have constants (c : E) : algebraMap E (RatFunc E) c ∈ R ↔ c ∈ A := by
    unfold R
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, hO]
  have kernel : RingHom.ker reduce = IsLocalRing.maximalIdeal R := by
    unfold reduce R
    rw [← RingHom.comap_ker, hker, IsLocalRing.maximalIdeal_comap]
  have polys (p : K[X]) :
      ∃ h : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ R,
        reduce ⟨_, h⟩ = algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) := by
    let y := algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)
    obtain ⟨mem, eq⟩ := hρ y
    have square := algebraMap_polynomial_map hX p
    have lifted : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ R := by
      apply ValuationSubring.mem_comap.mpr
      rw [square]
      exact mem
    exact ⟨lifted, (congrArg ρ (Subtype.ext square : O.comapHom (algebraMap (RatFunc E) FE)
      ⟨_, lifted⟩ = ⟨_, mem⟩)).trans eq⟩
  obtain ⟨mem, residue⟩ := residue_norm_eq_norm_residue_of_retraction K F E FE hfg hfgE hgen
    hX A hKA hArat O ρ hO hker hρ g hg
  let G : R := ⟨Algebra.norm (RatFunc E) (g : FE), ValuationSubring.mem_comap.mpr mem⟩
  have line := ord_placeInfty_eq_ord_placeInfty_add_sum_ord_placeOfPoint_of_reduction
    K E F A hKA hArat R reduce constants kernel polys G (Algebra.norm (RatFunc K) (ρ g))
    (Algebra.norm_ne_zero_iff.mpr hg) residue S (fun b h => ((inS b).mp h).2) covers
  rw [split]
  refine line.symm.trans ?_
  rw [poleSum_eq_sum, ← sum_restrict_eq_ord_norm hg Df hDf (placeInfty K)]
  exact Finset.sum_congr rfl fun w _ => by simp only [restrict_eq_placeInfty_iff w]

end Core

private theorem pole_detection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Divisor K F) (test : ∀ x : F, Transcendental K x → poleSum x D = 0) : D = 0 := by
  classical
  ext v
  by_cases hv : v ∈ D.support
  · obtain ⟨x, _, values⟩ := Place.exists_forall_ord_eq D.support
      (fun w => if w = v then -1 else 0)
    have atV : v.ord x = -1 := (values v hv).trans (ite_eq_left rfl)
    have total := test x (v.transcendental_of_ord_ne_zero (by rw [atV]; decide))
    have pole (w : Place K F) (hw : w ∈ D.support) : x ∉ w.toValuationSubring ↔ w = v := by
      rw [Place.integral_iff_order, values w hw]
      by_cases eq : w = v
      · rw [ite_eq_left eq]; exact iff_of_true (by decide) eq
      · rw [ite_eq_right eq]; exact iff_of_false (by decide) eq
    rw [poleSum_eq_sum, Finset.sum_eq_single_of_mem v hv] at total
    · rwa [ite_eq_left ((pole v hv).mpr rfl)] at total
    · exact fun w hw ne => ite_eq_right fun h => ne ((pole w hw).mp h)
  · exact Finsupp.notMem_support_iff.mp hv

end DeuringPrincipalDivisorReduction

open DeuringPrincipalDivisorReduction in
theorem _root_.AlgebraicCurve.Divisor.mapDomain_placeReduction_eq_ord_of_retraction
    (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE] [Algebra K F] [Algebra E FE]
    [Algebra K E] [Algebra F FE] [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    [IsCurveOver K F] [IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (A : ValuationSubring E) (r : Place E FE → Place K F)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (hr : ∀ (P : Place E FE) (f : F), f ∈ (r P).toValuationSubring ↔
      ∃ a : E, a ∈ A ∧
        P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE a) < 1)
    (O : ValuationSubring FE) (ρ : O →+* F)
    (hO : ∀ c : E, algebraMap E FE c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ f : F, ∃ h : algebraMap F FE f ∈ O, ρ ⟨algebraMap F FE f, h⟩ = f)
    (g : O) (hg : ρ g ≠ 0) (Dg : Divisor E FE) (hDg : ∀ P : Place E FE, Dg P = P.ord (g : FE))
    (v : Place K F) :
    Finsupp.mapDomain r Dg v = v.ord (ρ g) := by
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) (ρ g) hg
  have eq : Finsupp.mapDomain r Dg = D := by
    apply sub_eq_zero.mp
    apply pole_detection
    intro x hx
    have lifted : Transcendental E (algebraMap F FE x) := by
      apply transcendental_of_linearIndependent_pow
      simpa only [map_pow] using linearIndependent_of_constantFieldExtension_of_isAlgClosed
        K F E FE hfg hfgE hgen (linearIndependent_pow_of_transcendental hx)
    obtain ⟨base, tower, finite, coord⟩ :=
      AlgebraicCurve.FunctionField.exists_finite_ratFunc_algebra_with_X_eq hx
        (finiteDimensional_adjoin_of_transcendental_of_exists hfg hx)
    obtain ⟨ext, tower', finite', coord'⟩ :=
      AlgebraicCurve.FunctionField.exists_finite_ratFunc_algebra_with_X_eq lifted
        (finiteDimensional_adjoin_of_transcendental_of_exists hfgE lifted)
    have agree := core hfg hfgE hgen (coord'.trans (congrArg (algebraMap F FE) coord.symm))
      A r hKA hArat hr O ρ hO hker hρ g hg Dg hDg D hD
    rw [coord] at agree
    rw [poleSum_sub, agree, sub_self]
  rw [eq, hD]

end AlgebraicCurves.Divisors.Proofs.Divisor_mapDomain_placeReduction_eq_ord_of_retraction
