/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.Degree.DegNeZeroFiniteDimensionalAdjoin
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne

import Mathlib.GroupTheory.Sylow
import Nyll.AlgebraicCurves.Cohomology.SerrePairingTraceAlongEqSerrePairingPullback
import Nyll.AlgebraicCurves.Differentials.Trace.TraceMulEqAevalSmulDEqSmulDCoord
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
import Nyll.AlgebraicCurves.Places.Ramification.PlaceFiberCenterEquivariance

/-! # A lower bound for the wild different at a Galois place

The derivative of the orbit polynomial detects the order of the differential
of a parameter downstairs. We compute this in the stabilizer field, comparing
two parameters by the integral coefficient theorem in both directions.
A subgroup of order `p ^ a` acts trivially on the cotangent line, contributing
one extra order for every nonidentity element of that subgroup.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sub_one_add_pow_sub_one_le_ordDiff_D_of_isGalois
noncomputable section

open AlgebraicCurve KaehlerDifferential Polynomial

namespace HilbertWildLB

section OrdCalc

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

/-- The order filtration includes zero at every level. -/
def OrdGe (m : ℤ) (f : F) : Prop := f = 0 ∨ m ≤ v.ord f

theorem ordGe_zero (m : ℤ) : OrdGe v m 0 := Or.inl rfl

variable {v}

theorem ordGe_of_le {m : ℤ} {f : F} (h : m ≤ v.ord f) : OrdGe v m f := Or.inr h

theorem OrdGe.mono {m n : ℤ} {f : F} (h : OrdGe v n f) (hmn : m ≤ n) : OrdGe v m f := by
  exact Or.imp id (fun hi => hmn.trans hi) h

theorem OrdGe.le_ord {m : ℤ} {f : F} (h : OrdGe v m f) (hf : f ≠ 0) : m ≤ v.ord f := by
  exact Or.resolve_left h hf

theorem OrdGe.neg {m : ℤ} {f : F} (h : OrdGe v m f) : OrdGe v m (-f) := by
  unfold OrdGe at h ⊢
  rwa [neg_eq_zero, v.ord_neg]

theorem OrdGe.add {m : ℤ} {f g : F} (hf : OrdGe v m f) (hg : OrdGe v m g) : OrdGe v m (f + g) := by
  exact v.add_order_bound hf hg

theorem OrdGe.sub {m : ℤ} {f g : F} (hf : OrdGe v m f) (hg : OrdGe v m g) : OrdGe v m (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem OrdGe.mul {m n : ℤ} {f g : F} (hf : OrdGe v m f) (hg : OrdGe v n g) :
    OrdGe v (m + n) (f * g) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp h
  rw [v.ord_mul a b]
  exact add_le_add (hf.le_ord a) (hg.le_ord b)

theorem OrdGe.sum {ι : Type*} (s : Finset ι) {m : ℤ} {f : ι → F} (h : ∀ i ∈ s, OrdGe v m (f i)) :
    OrdGe v m (∑ i ∈ s, f i) := by
  exact v.eq_zero_or_le_ord_sum s f m h

theorem ord_add_eq_of_ordGe {m : ℤ} {f g : F} (hf0 : f ≠ 0) (hfm : v.ord f = m)
    (hg : OrdGe v (m + 1) g) : f + g ≠ 0 ∧ v.ord (f + g) = m := by
  rcases eq_or_ne g 0 with rfl | nz
  · rwa [add_zero, and_iff_right hf0]
  have strict : v.ord f < v.ord g := by rw [hfm]; exact hg.le_ord nz
  refine ⟨?_, (v.ord_add_eq_of_lt hf0 nz strict).trans hfm⟩
  intro zero
  exact strict.ne ((congrArg v.ord (eq_neg_of_add_eq_zero_left zero)).trans (v.ord_neg g))

theorem ord_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, f i ≠ 0) :
    v.ord (∏ i ∈ s, f i) = ∑ i ∈ s, v.ord (f i) := by
  apply v.ord_of_valuation
  rw [_root_.map_prod, Finset.prod_congr rfl
    (fun i hi => v.adicValuation_eq_exp_neg_ord (h i hi))]
  clear h
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, neg_zero, WithZero.exp_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, neg_add, WithZero.exp_add]

theorem ord_pow' (f : F) (n : ℕ) : v.ord (f ^ n) = n * v.ord f := by
  simpa only [zpow_natCast] using v.ord_zpow f (n : ℤ)

theorem algebraMap_eq_zero_of_ordGe {c : K} (h : OrdGe v 1 (algebraMap K F c)) : c = 0 := by
  exact (map_eq_zero_iff _ (algebraMap K F).injective).mp (Or.resolve_right h
    (by rw [v.ord_algebraMap]; decide))

theorem constant_unique {y : F} {a b : K} (ha : OrdGe v 1 (y - algebraMap K F a))
    (hb : OrdGe v 1 (y - algebraMap K F b)) : a = b := by
  exact ((v.hasValue_iff_vanishesAt_sub y a).mpr (v.vanishes_iff_cutoff.mpr ha)).unique
    ((v.hasValue_iff_vanishesAt_sub y b).mpr (v.vanishes_iff_cutoff.mpr hb))

theorem mem_of_ordGe_zero {y : F} (h : OrdGe v 0 y) : y ∈ v.toValuationSubring := by
  exact v.integral_iff_order.mpr (Or.elim h (fun eq => by rw [eq, v.ord_zero]) id)

theorem ordGe_zero_of_mem {y : F} (h : y ∈ v.toValuationSubring) : OrdGe v 0 y := by
  exact ordGe_of_le (v.ord_nonneg_of_mem h)

theorem exists_constant (hrat : v.IsRational) {y : F} (hy : OrdGe v 0 y) :
    ∃ c : K, OrdGe v 1 (y - algebraMap K F c) := by
  obtain ⟨c, value, _⟩ := v.exists_hasValue_of_surjective hrat (mem_of_ordGe_zero hy)
  exact ⟨c, v.vanishes_iff_cutoff.mp ((v.hasValue_iff_vanishesAt_sub y c).mp value)⟩

theorem constant_ne_zero {y : F} {c : K} (hy0 : y ≠ 0) (hy : v.ord y = 0)
    (hc : OrdGe v 1 (y - algebraMap K F c)) : c ≠ 0 := by
  intro eq
  have vanished := v.vanishes_iff_cutoff.mpr hc
  rw [eq, map_zero, sub_zero, v.vanishesAt_iff, or_iff_right hy0, hy] at vanished
  exact lt_irrefl _ vanished

end OrdCalc

section Transport

variable {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B] [Algebra A B]
  [IsScalarTower K A B]

/-- Identify the subfield generated by an element with that generated by its image. -/
def adjoinEquiv (y : A) :
    IntermediateField.adjoin K ({y} : Set A) ≃ₐ[K]
      IntermediateField.adjoin K ({algebraMap A B y} : Set B) :=
  let φ := IsScalarTower.toAlgHom K A B
  let R := IntermediateField.adjoin K ({y} : Set A)
  have image : R.map φ = IntermediateField.adjoin K ({algebraMap A B y} : Set B) := by
    unfold R
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  (IntermediateField.equivMap R φ).trans (IntermediateField.equivOfEq image)

theorem coe_adjoinEquiv (y : A) (r : IntermediateField.adjoin K ({y} : Set A)) :
    ((adjoinEquiv (K := K) (B := B) y r : IntermediateField.adjoin K ({algebraMap A B y} : Set B))
      : B) = algebraMap A B (r : A) := rfl

theorem finite_adjoin_left (y : A)
    [h : FiniteDimensional (IntermediateField.adjoin K ({algebraMap A B y} : Set B)) B] :
    Module.Finite (IntermediateField.adjoin K ({y} : Set A)) B := by
  let e := adjoinEquiv (K := K) (B := B) y
  refine Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl B) ?_
  apply RingHom.ext
  intro z
  change algebraMap (IntermediateField.adjoin K ({y} : Set A)) B (e.symm z) = (z : B)
  rw [IsScalarTower.algebraMap_apply _ A B]
  exact (coe_adjoinEquiv (B := B) y (e.symm z)).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply z))

theorem finiteDimensional_adjoin_of_tower (y : A)
    [FiniteDimensional (IntermediateField.adjoin K ({algebraMap A B y} : Set B)) B] :
    FiniteDimensional (IntermediateField.adjoin K ({y} : Set A)) A := by
  have : Module.Finite (IntermediateField.adjoin K ({y} : Set A)) B :=
    finite_adjoin_left y
  exact FiniteDimensional.left _ A B

theorem isSeparable_adjoin_right (y : A)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({y} : Set A)) B] :
    Algebra.IsSeparable (IntermediateField.adjoin K ({algebraMap A B y} : Set B)) B := by
  refine Algebra.IsSeparable.of_equiv_equiv
    (adjoinEquiv (K := K) (B := B) y).toRingEquiv (RingEquiv.refl B) ?_
  apply RingHom.ext
  intro z
  exact (coe_adjoinEquiv (B := B) y z).trans
    (IsScalarTower.algebraMap_apply (IntermediateField.adjoin K ({y} : Set A)) A B z).symm

end Transport

open AlgebraicCurves.Places.Proofs.Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord
open AlgebraicCurve.Place

section Der

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]

/-- Differentiate a function in the coordinate determined by `t`. -/
def der (t f : F) : F := Place.diffCoeff t (D K F f)

variable {K}
variable [PerfectField K] (w : F) [FiniteDimensional (IntermediateField.adjoin K ({w} : Set F)) F]
  (v : Place K F) {t : F} (ht : v.ord t = 1)

include w ht

theorem der_spec (f : F) : D K F f = der K t f • D K F t := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact (Place.diffCoeff_smul_D_of_ord_eq_one w v ht (D K F f)).symm

theorem der_eq_of_eq_smul {f g : F} (h : D K F f = g • D K F t) : der K t f = g := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact diffCoeff_eq_of_eq_smul_D_of_ord_eq_one w v ht h

theorem der_add (f g : F) : der K t (f + g) = der K t f + der K t g := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact map_add (derivationOfOrdEqOne w v ht) f g

theorem der_sub (f g : F) : der K t (f - g) = der K t f - der K t g := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact map_sub (derivationOfOrdEqOne w v ht) f g

theorem der_mul (f g : F) : der K t (f * g) = f * der K t g + g * der K t f := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact Derivation.leibniz (derivationOfOrdEqOne w v ht) f g

theorem der_algebraMap (c : K) : der K t (algebraMap K F c) = 0 := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact Derivation.map_algebraMap (derivationOfOrdEqOne w v ht) c

theorem der_zero : der K t (0 : F) = 0 := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact map_zero (derivationOfOrdEqOne w v ht)

theorem der_self : der K t t = 1 := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact derivationOfOrdEqOne_self w v ht

theorem der_pow (f : F) (n : ℕ) : der K t (f ^ n) = n * f ^ (n - 1) * der K t f := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  change derivationOfOrdEqOne w v ht (f ^ n) =
    n * f ^ (n - 1) * derivationOfOrdEqOne w v ht f
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem der_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    der K t (∑ i ∈ s, f i) = ∑ i ∈ s, der K t (f i) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({w} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  exact map_sum (derivationOfOrdEqOne w v ht) f s

theorem ordGe_der {f : F} (hf : OrdGe v 0 f) : OrdGe v 0 (der K t f) := by
  exact ordGe_zero_of_mem (derivationOfOrdEqOne_mem w v ht (mem_of_ordGe_zero hf))

end Der

/-- Above an intermediate field, the derivative of each regular element is an
integral multiple of the derivative of a parameter of the restricted place. -/
private theorem intermediate_multiple {K M : Type*} [Field K] [PerfectField K] [Field M]
    [Algebra K M] (x : M) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set M)) M]
    (P : Place K M) {t : M} (ht : P.ord t = 1)
    (S : IntermediateField K M) [FiniteDimensional S M] (u z : S)
    (hu : (P.restrict S).ord u = 1) (hz : z ∈ (P.restrict S).toValuationSubring) :
    ∃ c ∈ P.toValuationSubring, der K t (z : M) = c * der K t (u : M) := by
  have tr : Transcendental K u :=
    (P.restrict S).transcendental_of_ord_ne_zero (hu.trans_ne one_ne_zero)
  have trM : Transcendental K (algebraMap S M u) := by
    apply P.transcendental_of_ord_ne_zero
    rw [P.ord_restrict, hu, mul_one]
    exact Nat.cast_ne_zero.mpr (P.ramificationIndex_pos (F := S)).ne'
  have finiteM := finiteDimensional_adjoin_of_transcendental x trM
  have finite := finiteDimensional_adjoin_of_tower (K := K) (B := M) u
  have : IsCurveOver K S := isCurveOver_of_transcendental_of_perfectField tr finite
  have : Algebra.EssFiniteType K S := essFiniteType_of_transcendental_of_finiteDimensional tr finite
  obtain ⟨c, mem, expansion⟩ := exists_mem_D_eq_smul_D_of_isCurveOver (P.restrict S) hu hz
  refine ⟨c, mem, der_eq_of_eq_smul x P ht ?_⟩
  change D K M (algebraMap S M z) = (algebraMap S M c * der K t (u : M)) • D K M t
  rw [← KaehlerDifferential.map_D K K S M z, expansion, map_smul,
    algebra_compatible_smul M c, KaehlerDifferential.map_D, mul_smul, ← der_spec x P ht]
  rfl

section Galois

variable {K E M : Type*} [Field K] [Field E] [Field M]
  [Algebra K E] [Algebra K M] [Algebra E M] [IsScalarTower K E M]

attribute [local instance] Place.galoisPlaceAction

variable [FiniteDimensional E M] [IsGalois E M]

/-- The decomposition field with its original constant field. -/
def ZK (P : Place K M) : IntermediateField K M :=
  (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[E] M) P)).restrictScalars K
omit [FiniteDimensional E M] [IsGalois E M] in
theorem mem_ZK_iff (P : Place K M) (z : M) :
    z ∈ ZK (K := K) (E := E) P ↔ ∀ σ ∈ MulAction.stabilizer (M ≃ₐ[E] M) P, σ z = z := by
  rw [ZK, IntermediateField.mem_restrictScalars, IntermediateField.mem_fixedField_iff]
omit [FiniteDimensional E M] [IsGalois E M] in
theorem algebraMap_mem_ZK (P : Place K M) (c : K) : algebraMap K M c ∈ ZK (K := K) (E := E) P :=
  (ZK (K := K) (E := E) P).algebraMap_mem c
omit [FiniteDimensional E M] [IsGalois E M] in
theorem algebraMap_mem_ZK' (P : Place K M) (y : E) : algebraMap E M y ∈ ZK (K := K) (E := E) P :=
  (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[E] M) P)).algebraMap_mem y
omit [IsGalois E M] in
theorem finiteDimensional_ZK (P : Place K M) : FiniteDimensional (ZK (K := K) (E := E) P) M :=
  (inferInstance :
    FiniteDimensional (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[E] M) P)) M)
omit [FiniteDimensional E M] in
theorem isGalois_ZK (P : Place K M) : IsGalois (ZK (K := K) (E := E) P) M :=
  (inferInstance : IsGalois (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[E] M) P)) M)
omit [IsGalois E M] in
theorem finrank_ZK (P : Place K M) :
    Module.finrank (ZK (K := K) (E := E) P) M = Nat.card (MulAction.stabilizer (M ≃ₐ[E] M) P) :=
  IntermediateField.finrank_fixedField_eq_card _

omit [IsGalois E M] in
private theorem fixes_over_stabilizer (P : Place K M)
    (σ : M ≃ₐ[ZK (K := K) (E := E) P] M) :
    SemilinearAut.ofAlgAut (σ.restrictScalars K) • P = P := by
  let H := MulAction.stabilizer (M ≃ₐ[E] M) P
  let τ : M ≃ₐ[E] M := AlgEquiv.ofCommutes (e := σ.toRingEquiv)
    (fun y => σ.commutes ⟨algebraMap E M y, algebraMap_mem_ZK' P y⟩)
  have fixes : τ ∈ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun z hz => σ.commutes ⟨z, hz⟩)
  rw [IntermediateField.fixingSubgroup_fixedField] at fixes
  exact (Place.galois_smul_eq τ P).symm.trans (MulAction.mem_stabilizer_iff.mp fixes)

theorem fiberOver_ZK (P : Place K M) :
    haveI := finiteDimensional_ZK (K := K) (E := E) P
    haveI := isGalois_ZK (K := K) (E := E) P
    (P.restrict (ZK (K := K) (E := E) P)).fiberOver M = {P} := by
  let S := ZK (K := K) (E := E) P
  have : FiniteDimensional S M := finiteDimensional_ZK (E := E) P
  have : IsGalois S M := isGalois_ZK (E := E) P
  apply le_antisymm
  · intro Q mem
    obtain ⟨σ, eq⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq (F' := S) P Q
      ((Place.mem_fiberOver _).mp mem)
    exact Finset.mem_singleton.mpr (eq.symm.trans (fixes_over_stabilizer P σ))
  · exact Finset.singleton_subset_iff.mpr ((Place.mem_fiberOver _).mpr rfl)

theorem ramificationIndex_ZK (P : Place K M) (hdeg : P.deg = 1) :
    P.ramificationIndex (ZK (K := K) (E := E) P) =
      Nat.card (MulAction.stabilizer (M ≃ₐ[E] M) P) := by
  let S := ZK (K := K) (E := E) P
  have : FiniteDimensional S M := finiteDimensional_ZK (E := E) P
  have : IsGalois S M := isGalois_ZK (E := E) P
  have full : MulAction.stabilizer (M ≃ₐ[S] M) P = ⊤ := by
    apply top_unique
    intro σ _
    exact MulAction.mem_stabilizer_iff.mpr ((Place.galois_smul_eq σ P).trans
      (fixes_over_stabilizer P σ))
  change P.ramificationIndex S = _
  rw [← Place.card_galois_stabilizer_eq_ramificationIndex_of_deg_eq_one P hdeg, full,
    Subgroup.card_top, IsGalois.card_aut_eq_finrank]
  exact finrank_ZK (E := E) P

theorem dvd_ord_of_mem_ZK (P : Place K M) (hdeg : P.deg = 1) {z : M}
    (hz : z ∈ ZK (K := K) (E := E) P) :
    (Nat.card (MulAction.stabilizer (M ≃ₐ[E] M) P) : ℤ) ∣ P.ord z := by
  let S := ZK (K := K) (E := E) P
  have : FiniteDimensional S M := finiteDimensional_ZK (E := E) P
  refine ⟨(P.restrict S).ord ⟨z, hz⟩, ?_⟩
  exact (P.ord_restrict (F := S) ⟨z, hz⟩).trans
    (congrArg (fun n : ℕ => (n : ℤ) * (P.restrict S).ord ⟨z, hz⟩)
      (ramificationIndex_ZK P hdeg))

end Galois

section Vieta

variable {M : Type*} [CommRing M]

omit [CommRing M] in
theorem map_univ_erase_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq M]
    (g : G → M) :
    ((Finset.univ : Finset G).val.map g).erase (g 1) = ((Finset.univ.erase (1 : G)).val).map g := by
  rw [Finset.erase_val]
  exact (Multiset.map_erase_of_mem g _ (Finset.mem_univ (1 : G))).symm

omit [CommRing M] in
theorem map_univ_mul_left {G : Type*} [Group G] [Fintype G] (g : G → M) (τ : G) :
    ((Finset.univ : Finset G).val.map fun σ => g (τ * σ)) = (Finset.univ : Finset G).val.map g := by
  let e := Equiv.mulLeft τ
  have eq := congrArg (fun s : Finset G => s.val.map g) (Finset.map_univ_equiv e)
  simpa only [Finset.map_val, Multiset.map_map, Function.comp_def, e] using! eq

end Vieta

section Main

open AlgebraicCurves.Differentials.Proofs
open Exists_trace_mul_eq_aeval_of_forall_exists_smul_D_eq_smul_dCoord.AlgebraicCurve
open AlgebraicCurves.Cohomology.Proofs.SerrePairingTracePullback.AlgebraicCurve

variable {K E M : Type*} [Field K] [IsAlgClosed K] [Field E] [Field M]
  [Algebra K E] [Algebra K M] [Algebra E M] [IsScalarTower K E M]
  [FiniteDimensional E M] [IsGalois E M]

attribute [local instance] Place.galoisPlaceAction

omit [IsAlgClosed K] [FiniteDimensional E M] [IsGalois E M] in
/-- A stabilizer element of p-power order acts trivially on the cotangent line. -/
private theorem wild_parameter (p a : ℕ) [Fact p.Prime] [CharP K p]
    (P : Place K M) (hrat : P.IsRational) {t : M} (ht : P.ord t = 1) (ht0 : t ≠ 0)
    (σ : M ≃ₐ[E] M) (fixed : σ • P = P) (power : σ ^ (p ^ a) = 1) :
    OrdGe P 2 (t - σ t) := by
  let ratio (τ : M ≃ₐ[E] M) := τ t * t⁻¹
  have ratio_one : ratio 1 = 1 := mul_inv_cancel₀ ht0
  have nz := (map_ne_zero σ).mpr ht0
  have mem : ratio σ ∈ P.toValuationSubring := by
    rw [P.integral_iff_order]
    unfold ratio
    rw [P.ord_mul nz (inv_ne_zero ht0), P.ord_inv, Place.ord_galois_apply_of_fix fixed,
      add_neg_cancel]
  obtain ⟨b, value, _⟩ := P.exists_hasValue_of_surjective hrat mem
  have transport {y : M} {c : K} (v : P.HasValue y c) : P.HasValue (σ y) c := by
    rw [P.hasValue_iff_vanishesAt_sub, P.vanishesAt_iff] at v ⊢
    have comm : σ (algebraMap K M c) = algebraMap K M c := (σ.restrictScalars K).commutes c
    rw [← comm, ← _root_.map_sub, map_eq_zero, Place.ord_galois_apply_of_fix fixed]
    exact v
  have iter (n : ℕ) : P.HasValue (ratio (σ ^ n)) (b ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ratio_one]
      exact P.hasValue_one
    | succ n ih =>
      have step (τ : M ≃ₐ[E] M) : ratio (σ * τ) = σ (ratio τ) * ratio σ := by
        unfold ratio
        rw [_root_.map_mul, map_inv₀]
        change _ = ((σ * τ) t * (σ t)⁻¹) * (σ t * t⁻¹)
        rw [mul_assoc, inv_mul_cancel_left₀ nz]
      rw [pow_succ' σ, step, pow_succ b]
      exact (transport ih).mul value
  have trivial : b = 1 := by
    apply (iterateFrobenius K p a).injective
    rw [map_one, iterateFrobenius_def]
    have h := iter (p ^ a)
    rw [power, ratio_one] at h
    exact h.unique P.hasValue_one
  rw [trivial, P.hasValue_iff_vanishesAt_sub, map_one] at value
  have cut : OrdGe P 1 (ratio σ - 1) := P.vanishes_iff_cutoff.mp value
  have difference : t - σ t = -((ratio σ - 1) * t) := by
    unfold ratio
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one, neg_sub]
  rw [difference]
  exact (cut.mul (ordGe_of_le ht.ge)).neg

theorem main (p : ℕ) [Fact p.Prime] [CharP K p]
    (x : E) [FiniteDimensional (IntermediateField.adjoin K ({algebraMap E M x} : Set M)) M]
    (P : Place K M) (hx : (P.restrict E).ord x = 1)
    (a : ℕ) (ha : (p : ℤ) ^ a ∣ P.ord (algebraMap E M x)) :
    P.ord (algebraMap E M x) - 1 + ((p : ℤ) ^ a - 1) ≤
      P.ordDiff (D K M (algebraMap E M x)) := by
  classical
  let xM := algebraMap E M x
  let e := P.ramificationIndex E
  let I := MulAction.stabilizer (M ≃ₐ[E] M) P
  let : Fintype I := Fintype.ofFinite I
  have he0 : 0 < e := P.ramificationIndex_pos (F := E)
  have hordx : P.ord xM = e := (P.ord_restrict x).trans
    (by rw [hx, mul_one])
  have tr := P.transcendental_of_ord_ne_zero (t := xM)
    (hordx.trans_ne (Nat.cast_ne_zero.mpr he0.ne'))
  have : IsCurveOver K M := isCurveOver_of_transcendental_of_perfectField tr
    (inferInstance : FiniteDimensional (IntermediateField.adjoin K ({xM} : Set M)) M)
  have hdeg := IsCurveOver.deg_eq_one_of_isAlgClosed P
  have hrat := P.isRational_iff_deg_eq_one.mpr hdeg
  have hcardI := Place.card_galois_stabilizer_eq_ramificationIndex_of_deg_eq_one (F := E) P hdeg
  change Nat.card I = e at hcardI
  have hcardI' : Fintype.card I = e := Nat.card_eq_fintype_card.symm.trans hcardI
  let S := ZK (K := K) (E := E) P
  have : FiniteDimensional S M := finiteDimensional_ZK (E := E) P
  have scale (y : S) : P.ord (y : M) = (e : ℤ) * (P.restrict S).ord y := by
    have index : P.ramificationIndex S = e := (ramificationIndex_ZK (E := E) P hdeg).trans hcardI
    exact (P.ord_restrict (F := S) y).trans (by rw [index])
  have parameter (y : S) (hy : P.ord (y : M) = e) : (P.restrict S).ord y = 1 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr he0.ne' : (e : ℤ) ≠ 0)
    rw [← scale, hy, mul_one]
  let base : S := ⟨xM, algebraMap_mem_ZK' P x⟩
  have uniform := parameter base hordx
  let t := P.orderUniformizer
  have ht : P.ord t = 1 := P.ord_uniformizer
  have ht0 : t ≠ 0 := fun eq => zero_ne_one (P.ord_zero.symm.trans
    ((congrArg P.ord eq).symm.trans ht))
  have hordGe_t : OrdGe P 1 t := ordGe_of_le ht.ge
  let h := der K t xM
  let d := P.ord h
  have hh0 : h ≠ 0 := by
    have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set E)) E :=
      finiteDimensional_adjoin_of_tower (B := M) x
    have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set E)) E :=
      Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({xM} : Set M)) M :=
      Algebra.IsAlgebraic.of_finite _ _
    let φ := IsScalarTower.toAlgHom K E M
    have sep : SeparableAlong K φ := by
      have eqAlg : algebraAlong φ = (inferInstance : Algebra E M) :=
        Algebra.algebra_ext _ _ fun _ => rfl
      unfold SeparableAlong
      rw [eqAlg]
      infer_instance
    obtain ⟨a, eq⟩ := exists_eq_smul_pullbackAlong φ sep
      (Place.D_ne_zero_of_ord_eq_one x (P.restrict E) hx) (D K M t)
    rw [Differential.pullbackAlong_D] at eq
    change D K M t = a • D K M xM at eq
    intro zero
    have killed : D K M xM = 0 :=
      (der_spec xM P ht xM).trans ((congrArg (· • D K M t) zero).trans (zero_smul M _))
    exact Place.D_ne_zero_of_ord_eq_one xM P ht (by rw [eq, killed, smul_zero])
  have hR' (z : M) (hz : z ∈ S) (regular : OrdGe P 0 z) : OrdGe P d (der K t z) := by
    obtain ⟨c, mem, eq⟩ := intermediate_multiple xM P ht S base ⟨z, hz⟩ uniform
      (by rw [Place.restrict_toValuationSubring]; exact mem_of_ordGe_zero regular)
    change der K t z = c * h at eq
    rw [eq]
    exact ((ordGe_zero_of_mem mem).mul (ordGe_of_le (le_refl d) : OrdGe P d h)).mono
      (zero_add d).ge
  let g (σ : I) := (σ : M ≃ₐ[E] M) t
  have hg1 : g 1 = t := rfl
  have hordg (σ : I) : P.ord (g σ) = 1 :=
    (Place.ord_galois_apply_of_fix (MulAction.mem_stabilizer_iff.mp σ.property) t).trans ht
  have hg0 (σ : I) : g σ ≠ 0 := (map_ne_zero (σ : M ≃ₐ[E] M)).mpr ht0
  let orbit (σ : I) : M[X] := X - C (g σ)
  let f := ∏ σ : I, orbit σ
  have factor : f = (X - C t) * ∏ σ ∈ Finset.univ.erase (1 : I), orbit σ :=
    (Finset.mul_prod_erase _ orbit (Finset.mem_univ (1 : I))).symm
  have root : f.eval t = 0 := by
    rw [factor, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have product : f.derivative.eval t = ∏ σ ∈ Finset.univ.erase (1 : I), (t - g σ) := by
    rw [factor, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero]
    simp only [eval_prod, orbit, eval_sub, eval_X, eval_C]
  have hcoefZ (k : ℕ) : f.coeff k ∈ S := by
    apply (mem_ZK_iff P _).mpr
    intro τ mem
    have fixed : f.map τ.toRingEquiv.toRingHom = f := by
      unfold f
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft (⟨τ, mem⟩ : I)) _ _ (fun σ => ?_)
      simp only [orbit, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have eq := congrArg (fun q : M[X] => q.coeff k) fixed
    simp only [Polynomial.coeff_map] at eq
    exact eq
  have hcoefO (k : ℕ) : OrdGe P 0 (f.coeff k) := by
    let lift (σ : I) : P.toValuationSubring := ⟨g σ,
      P.integral_iff_order.mpr (by rw [hordg]; exact zero_le_one)⟩
    let q := ∏ σ : I, (X - C (lift σ))
    have lifts : q.map (algebraMap P.toValuationSubring M) = f := by
      simp only [q, f, orbit, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]; rfl
    apply ordGe_zero_of_mem
    rw [← lifts, Polynomial.coeff_map]
    exact (q.coeff k).property
  have hordc0 : P.ord (f.coeff 0) = e := by
    rw [coeff_zero_eq_eval_zero]
    unfold f
    simp only [eval_prod, orbit, eval_sub, eval_X, eval_C, zero_sub]
    rw [ord_prod _ _ (fun σ _ => neg_ne_zero.mpr (hg0 σ))]
    simp only [P.ord_neg, hordg, Finset.sum_const, Finset.card_univ, hcardI',
      Nat.smul_one_eq_cast]
  have hderc0 : der K t (f.coeff 0) ≠ 0 ∧ P.ord (der K t (f.coeff 0)) = d := by
    let constantTerm : S := ⟨f.coeff 0, hcoefZ 0⟩
    have uniform' := parameter constantTerm hordc0
    have mem : base ∈ (P.restrict S).toValuationSubring :=
      (P.restrict S).integral_iff_order.mpr (by rw [uniform]; exact zero_le_one)
    obtain ⟨c, regular, eq⟩ := intermediate_multiple xM P ht S constantTerm base uniform' mem
    change h = c * der K t (f.coeff 0) at eq
    have nz := mul_ne_zero_iff.mp (eq.symm.trans_ne hh0)
    refine ⟨nz.2, le_antisymm ?_ ((hR' _ (hcoefZ 0) (hcoefO 0)).le_ord nz.2)⟩
    unfold d
    rw [eq, P.ord_mul nz.1 nz.2]
    exact le_add_of_nonneg_left (P.ord_nonneg_of_mem regular)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({xM} : Set M)) M :=
    Algebra.IsAlgebraic.of_finite _ _
  let δ := derivationOfOrdEqOne xM P ht
  have scalar : δ t = 1 := derivationOfOrdEqOne_self xM P ht
  let term (i : ℕ) := δ (f.coeff i) * t ^ i
  have chain : f.derivative.eval t = -(∑ i ∈ f.support, term i) := by
    have eq := DedekindTraceProof.derivation_eval δ f t
    rw [root, map_zero, scalar, mul_one, Polynomial.sum_def] at eq
    exact eq_neg_of_add_eq_zero_left eq.symm
  have inSupport : 0 ∈ f.support := by
    apply Polynomial.mem_support_iff.mpr
    intro zero
    rw [zero, P.ord_zero] at hordc0
    omega
  have lead : (∑ i ∈ f.support, term i) ≠ 0 ∧ P.ord (∑ i ∈ f.support, term i) = d := by
    rw [← Finset.add_sum_erase _ _ inSupport]
    have eq : term 0 = der K t (f.coeff 0) := by
      simpa only [term, δ, pow_zero, mul_one] using! derivationOfOrdEqOne_apply xM P ht (f.coeff 0)
    rw [eq]
    apply ord_add_eq_of_ordGe hderc0.1 hderc0.2
    apply OrdGe.sum
    intro i mem
    have nz := (Finset.mem_erase.mp mem).1
    have high : OrdGe P 1 (t ^ i) := ordGe_of_le (by rw [ord_pow', ht, mul_one]; omega)
    exact (hR' _ (hcoefZ i) (hcoefO i)).mul high
  have hfac0 : ∀ σ ∈ Finset.univ.erase (1 : I), t - g σ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    rw [← product, chain]
    exact neg_ne_zero.mpr lead.1
  have hdsum : d = ∑ σ ∈ Finset.univ.erase (1 : I), P.ord (t - g σ) := by
    rw [← ord_prod _ _ hfac0, ← product, chain, P.ord_neg, lead.2]
  have divides : p ^ a ∣ Nat.card I := by
    rw [hcardI]
    change (p : ℤ) ^ a ∣ P.ord xM at ha
    rw [hordx] at ha
    exact_mod_cast ha
  obtain ⟨W, size⟩ := Sylow.exists_subgroup_card_pow_prime (G := I) p divides
  have wild (σ : I) (member : σ ∈ W) : OrdGe P 2 (t - g σ) := by
    have eq : (⟨σ, member⟩ : W) ^ (p ^ a) = 1 := by rw [← size]; exact pow_card_eq_one'
    have power : σ ^ (p ^ a) = 1 := congrArg Subtype.val eq
    exact wild_parameter p a P hrat ht ht0 (σ : M ≃ₐ[E] M)
      (MulAction.mem_stabilizer_iff.mp σ.property) (congrArg Subtype.val power)
  have lower (σ : I) :
      1 + (if σ ∈ W then (1 : ℤ) else 0) ≤
        P.ord (t - g σ) + (if σ = 1 then 2 else 0) := by
    by_cases id : σ = 1
    · subst σ
      rw [hg1, sub_self, P.ord_zero, ite_eq_left W.one_mem, ite_eq_left rfl]
      decide
    have mem := Finset.mem_erase.mpr ⟨id, Finset.mem_univ σ⟩
    rw [ite_eq_right id, add_zero]
    split_ifs with h
    · exact (wild σ h).le_ord (hfac0 σ mem)
    · rw [add_zero]
      exact (hordGe_t.sub (ordGe_of_le (hordg σ).ge)).le_ord (hfac0 σ mem)
  have total : (∑ σ : I, (1 + (if σ ∈ W then (1 : ℤ) else 0))) ≤
      ∑ σ : I, (P.ord (t - g σ) + (if σ = 1 then 2 else 0)) :=
    Finset.sum_le_sum fun σ _ => lower σ
  have cardW : (Finset.univ.filter (fun σ : I => σ ∈ W)).card = p ^ a := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact size
  have all : ∑ σ : I, P.ord (t - g σ) = d := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : I)), hg1, sub_self, P.ord_zero,
      zero_add, ← hdsum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    hcardI', Nat.smul_one_eq_cast, Finset.sum_boole, cardW, all, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), Nat.cast_pow] at total
  change P.ord xM - 1 + ((p : ℤ) ^ a - 1) ≤ d
  rw [hordx]
  omega

end Main

end HilbertWildLB

theorem _root_.AlgebraicCurve.Place.sub_one_add_pow_sub_one_le_ordDiff_D_of_isGalois
    {K E M : Type*} [Field K] [IsAlgClosed K] [Field E] [Field M]
    [Algebra K E] [Algebra K M] [Algebra E M] [IsScalarTower K E M]
    [FiniteDimensional E M] [IsGalois E M]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (x : E) [FiniteDimensional (IntermediateField.adjoin K ({algebraMap E M x} : Set M)) M]
    (P : Place K M) (hx : (P.restrict E).ord x = 1)
    (a : ℕ) (ha : (p : ℤ) ^ a ∣ P.ord (algebraMap E M x)) :
    P.ord (algebraMap E M x) - 1 + ((p : ℤ) ^ a - 1) ≤
      P.ordDiff (D K M (algebraMap E M x)) :=
  HilbertWildLB.main p x P hx a ha

end
end AlgebraicCurves.Places.Proofs.Place_sub_one_add_pow_sub_one_le_ordDiff_D_of_isGalois
end ProofImplementation
