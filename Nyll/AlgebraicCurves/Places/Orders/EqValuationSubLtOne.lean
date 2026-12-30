/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.TensorProduct.Free
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexEqFinrank
public import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental

import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Nyll.AlgebraicCurves.Places.Orders.FinsetSumOrdSubAlgebraMapEqFinrank

/-!
# Uniqueness of the place centred on an embedding

The tensor product realizes evaluation on the compositum of the two
rings. For a fixed transcendental parameter, base change gives a surjection
from a finite free module onto the extended field. The sum of positive
orders bounds the size of the fibre by that module's rank. All embeddings
over the parameter already have centres there.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_eq_of_forall_valuation_sub_lt_one_of_constantFieldExtension
attribute [-instance] AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

open _root_.AlgebraicCurve
open scoped TensorProduct IntermediateField

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace CentredPlaceRigidity
open _root_.AlgebraicCurve

section General

variable {E FE : Type*} [Field E] [Field FE] [Algebra E FE]

private theorem vanishes (P : Place E FE) {y : FE}
    (hy : P.toValuationSubring.valuation y < 1) : P.VanishesAt y :=
  ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
    (P.toValuationSubring.mem_nonunits_iff.mpr hy)

theorem mem_of_valuation_lt_one (P : Place E FE) {y : FE}
    (hy : P.toValuationSubring.valuation y < 1) : y ∈ P.toValuationSubring :=
  P.toValuationSubring.nonunits_subset (P.toValuationSubring.mem_nonunits_iff.mpr hy)

theorem adicValuation_lt_one_of_valuation_lt_one (P : Place E FE) {y : FE}
    (hy : P.toValuationSubring.valuation y < 1) : P.adicValuation y < 1 := by
  obtain ⟨mem, maximal⟩ := vanishes P hy
  exact (P.mem_maximalIdeal_iff_adicValuation_lt_one ⟨_, mem⟩).mp maximal

theorem ord_ne_zero_of_valuation_lt_one (P : Place E FE) {y : FE} (hy0 : y ≠ 0)
    (hy : P.toValuationSubring.valuation y < 1) : P.ord y ≠ 0 :=
  ((P.vanishesAt_iff.mp (vanishes P hy)).resolve_left hy0).ne'

theorem eq_zero_of_valuation_algebraMap_lt_one (P : Place E FE) {c : E}
    (hc : P.toValuationSubring.valuation (algebraMap E FE c) < 1) : c = 0 :=
  Classical.byContradiction fun ne => hc.ne (P.valuation_algebraMap_eq_one ne)

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra K E] [Algebra F FE]

theorem centre_unique (P : Place E FE) {σ τ : F →ₐ[K] E}
    (hσ : ∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (σ f)) < 1)
    (hτ : ∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (τ f)) < 1) :
    σ = τ := by
  apply AlgHom.ext
  intro f
  have d := (vanishes P (hτ f)).sub (vanishes P (hσ f))
  rw [sub_sub_sub_cancel_left, ← map_sub, P.vanishesAt_iff, P.ord_algebraMap] at d
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E FE).injective).mp
    (d.resolve_right (lt_irrefl _)))

theorem algebraMap_mem_of_centred (P : Place E FE) {σ : F →ₐ[K] E}
    (hσ : ∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (σ f)) < 1)
    (f : F) : algebraMap F FE f ∈ P.toValuationSubring := by
  simpa only [sub_add_cancel] using
    add_mem (mem_of_valuation_lt_one P (hσ f)) (P.algebraMap_mem' (σ f))

end General

section Span

theorem span_eq_top_of_adjoin_eq_top {E L M : Type*} [Field E] [Field L] [Field M] [Algebra E L]
    [Algebra L M] [Algebra E M] [IsScalarTower E L M] {ι : Type*} [Finite ι] (b : ι → M)
    (hmul : ∀ i j, b i * b j ∈ Submodule.span L (Set.range b))
    (h1 : (1 : M) ∈ Submodule.span L (Set.range b))
    {T : Set M} (hT : T ⊆ Submodule.span L (Set.range b))
    (hgen : IntermediateField.adjoin E T = ⊤) :
    Submodule.span L (Set.range b) = ⊤ := by
  let S := Submodule.span L (Set.range b)
  have closed : S * S ≤ S := by
    dsimp only [S]
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hmul i j
  let A : Subalgebra L M :=
    { carrier := S
      add_mem' := S.add_mem
      mul_mem' := fun ha hb => closed (Submodule.mul_mem_mul ha hb)
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c h1 }
  have : FiniteDimensional L A := FiniteDimensional.span_of_finite L (Set.finite_range b)
  let B := Algebra.IsAlgebraic.toIntermediateField A
  have full : (⊤ : IntermediateField E M) ≤ B.restrictScalars E :=
    hgen ▸ (show IntermediateField.adjoin E T ≤ B.restrictScalars E from
      IntermediateField.adjoin_le_iff.mpr hT)
  exact top_unique fun x _ => full (IntermediateField.mem_top (x := x))

end Span

section Setup

variable {K F E FE : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Field FE]
  [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE] [IsScalarTower K E FE]
  [IsScalarTower K F FE]

theorem transcendental_algebraMap [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    {x : F} (hx : Transcendental K x) : Transcendental E (algebraMap F FE x) := by
  apply AlgebraicCurve.transcendental_iff_linearIndependent_pow.mpr
  simpa only [map_pow] using linearIndependent_of_constantFieldExtension_of_isAlgClosed
    K F E FE hfg hfgE hgen (AlgebraicCurve.linearIndependent_pow_of_transcendental hx)

variable (K F E FE) in
/-- The constant-extension comparison map. -/
noncomputable def mulMap : E ⊗[K] F →ₐ[E] FE :=
  Algebra.TensorProduct.lift (Algebra.ofId E FE) (IsScalarTower.toAlgHom K F FE)
    fun _ _ => Commute.all _ _

@[scoped simp]
theorem mulMap_tmul (c : E) (f : F) :
    mulMap K F E FE (c ⊗ₜ f) = algebraMap E FE c * algebraMap F FE f := rfl

/-- Evaluation at an embedding, linear over the larger constant field. -/
noncomputable def evalMap (e : F →ₐ[K] E) : E ⊗[K] F →ₐ[E] E :=
  Algebra.TensorProduct.lift (AlgHom.id E E) e fun _ _ => Commute.all _ _

@[scoped simp]
theorem evalMap_tmul (e : F →ₐ[K] E) (c : E) (f : F) : evalMap e (c ⊗ₜ f) = c * e f := rfl

private theorem valuation_of_specialization {A : Type*} [CommRing A] [Algebra E A]
    (j : A →ₐ[E] FE) (inj : Function.Injective j) (φ : A →ₐ[E] E) :
    ∃ B : ValuationSubring FE, (∀ c : E, algebraMap E FE c ∈ B) ∧
      ∀ a, φ a = 0 → j a ∈ B.nonunits := by
  let iso := AlgEquiv.ofInjective j inj
  let ψ := φ.comp iso.symm.toAlgHom
  obtain ⟨B, contains, localizes⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := j.range.toSubring)
      (RingHom.ker ψ.toRingHom) (RingHom.ker_ne_top _)
  refine ⟨B, fun c => contains (j.range.algebraMap_mem c), fun a ha => ?_⟩
  refine localizes ⟨iso a, ?_, rfl⟩
  change φ (iso.symm (iso a)) = 0
  rw [iso.symm_apply_apply, ha]

theorem exists_centred [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (e : F →ₐ[K] E) :
    ∃ P : Place E FE, ∀ f : F,
      P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1 := by
  obtain ⟨B, constants, reduce⟩ := valuation_of_specialization (mulMap K F E FE)
    (constantExtensionMulMap_injective hfg (hfgE.imp fun _ h => h.1) hgen) (evalMap e)
  have atPoint (f : F) : algebraMap F FE f - algebraMap E FE (e f) ∈ B.nonunits := by
    have step := reduce (1 ⊗ₜ[K] f - algebraMap E (E ⊗[K] F) (e f)) (by
      rw [map_sub, evalMap_tmul, one_mul, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self])
    simpa only [map_sub, mulMap_tmul, map_one, one_mul, AlgHom.commutes] using step
  obtain ⟨x, tr, _⟩ := id hfg
  have proper : B ≠ ⊤ := by
    intro full
    have z := (B.mem_nonunits_iff_or.mp (atPoint x)).resolve_right
      (fun outside => outside (by rw [full]; exact ValuationSubring.mem_top _))
    apply transcendental_algebraMap hfg hfgE hgen tr
    rw [sub_eq_zero.mp z]
    exact isAlgebraic_algebraMap (e x)
  obtain ⟨t, _, fin⟩ := hfgE
  obtain ⟨p, ring⟩ := Place.exists_of_valuationSubring_of_finiteDimensional t B constants proper
  refine ⟨p, fun f => ?_⟩
  rw [ring, ← ValuationSubring.mem_nonunits_iff]
  exact atPoint f

private theorem scalar_extension_bound (x : F) [FiniteDimensional K⟮x⟯ F]
    (full : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤) :
    FiniteDimensional E⟮algebraMap F FE x⟯ FE ∧
      Module.finrank E⟮algebraMap F FE x⟯ FE ≤ Module.finrank K⟮x⟯ F := by
  let A := K⟮x⟯
  let B := E⟮algebraMap F FE x⟯
  have inside : A ≤ (B.restrictScalars K).comap (IsScalarTower.toAlgHom K F FE) :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self E _)
  let : Algebra A FE := ((algebraMap F FE).comp (algebraMap A F)).toAlgebra
  let : Algebra A B :=
    ((algebraMap A FE).codRestrict B.toSubring fun a => inside a.property).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := FE) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := F) (A := FE) fun _ => rfl
  let m : B ⊗[A] F →ₐ[B] FE := Algebra.TensorProduct.lift (Algebra.ofId B FE)
    (IsScalarTower.toAlgHom A F FE) fun _ _ => Commute.all _ _
  have : Module.Finite B m.range :=
    Module.Finite.of_surjective m.rangeRestrict.toLinearMap m.rangeRestrict_surjective
  let L := Algebra.IsAlgebraic.toIntermediateField m.range
  have covers : (⊤ : IntermediateField E FE) ≤ L.restrictScalars E := by
    rw [← full]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨y, rfl⟩
    refine ⟨(1 : B) ⊗ₜ[A] y, ?_⟩
    change algebraMap B FE 1 * algebraMap F FE y = _
    rw [map_one, one_mul]
  have onto : Function.Surjective m.toLinearMap :=
    fun z => covers (IntermediateField.mem_top (x := z))
  have finite : Module.Finite B FE := Module.Finite.of_surjective m.toLinearMap onto
  exact ⟨finite,
    (m.toLinearMap.finrank_le_finrank_of_surjective onto).trans_eq Module.finrank_baseChange⟩

private theorem unique_of_count {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) (total : ∀ a, ∃ b, R a b)
    (separates : ∀ a a' b, R a b → R a' b → a = a')
    (bound : Fintype.card B ≤ Fintype.card A) {a : A} {b c : B}
    (hb : R a b) (hc : R a c) : b = c := by
  choose f hf using total
  have inj : Function.Injective f := fun i j eq =>
    separates i j (f j) (eq ▸ hf i) (hf j)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, le_antisymm (Fintype.card_le_of_injective f inj) bound⟩).2
  have atA (d : B) (hd : R a d) : d = f a := by
    obtain ⟨i, rfl⟩ := onto d
    exact congrArg f (separates i a _ (hf i) hd)
  exact (atA b hb).trans (atA c hc).symm

end Setup

end AlgebraicCurve.CentredPlaceRigidity

open AlgebraicCurve.CentredPlaceRigidity in
theorem _root_.AlgebraicCurve.Place.eq_of_forall_valuation_sub_lt_one_of_constantFieldExtension
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (E FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE] [IsAlgClosed E] [IsCurveOver E FE]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (e : F →ₐ[K] E) (P Q : Place E FE)
    (hP : ∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1)
    (hQ : ∀ f : F, Q.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1) :
    P = Q := by
  classical
  obtain ⟨x, tr, finite⟩ := id hfg
  let A := K⟮x⟯
  let y := algebraMap F FE x
  have ty := transcendental_algebraMap hfg hfgE hgen tr
  obtain ⟨fd, bound⟩ := scalar_extension_bound (K := K) x hgen
  obtain ⟨S, support, degree⟩ :=
    exists_finset_sum_ord_sub_algebraMap_eq_finrank_of_isAlgClosed E y ty fd (e x)
  let : Algebra A E := (e.comp A.val).toRingHom.toAlgebra
  have : IsScalarTower K A E :=
    IsScalarTower.of_algebraMap_eq fun c => ((e.comp A.val).commutes c).symm
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : Algebra.IsSeparable A F := Algebra.IsSeparable.of_integral _ _
  have size : Fintype.card S ≤ Fintype.card (F →ₐ[A] E) := by
    rw [Fintype.card_coe, AlgHom.card A F E]
    refine le_trans ?_ bound
    have le : (S.card : ℤ) ≤ (Module.finrank E⟮y⟯ FE : ℤ) := by
      rw [← degree, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have := (support v).mp hv
      omega
    exact_mod_cast le
  let R (σ : F →ₐ[A] E) (v : Place E FE) :=
    ∀ f : F, v.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (σ f)) < 1
  have inside (σ : F →ₐ[A] E) (v : Place E FE) (hv : R σ v) : v ∈ S := by
    have eq : σ x = e x := σ.commutes (IntermediateField.AdjoinSimple.gen K x)
    have small := vanishes v (hv x)
    rw [eq, v.vanishesAt_iff] at small
    apply (support v).mpr
    exact small.resolve_left (fun zero => ty (by
      rw [sub_eq_zero.mp zero]
      exact isAlgebraic_algebraMap _))
  have total (σ : F →ₐ[A] E) : ∃ v : S, R σ v.val := by
    obtain ⟨v, hv⟩ := exists_centred hfg hfgE hgen (σ.restrictScalars K)
    exact ⟨⟨v, inside σ v hv⟩, hv⟩
  have sep (σ τ : F →ₐ[A] E) (v : S) (hs : R σ v.val) (ht : R τ v.val) : σ = τ :=
    AlgHom.restrictScalars_injective K
      (centre_unique v.val (σ := σ.restrictScalars K) (τ := τ.restrictScalars K) hs ht)
  let eA : F →ₐ[A] E := { e.toRingHom with commutes' := fun _ => rfl }
  have same : (⟨P, inside eA P hP⟩ : S) = ⟨Q, inside eA Q hQ⟩ :=
    unique_of_count (fun σ (v : S) => R σ v.val) total sep size (a := eA) hP hQ
  exact congrArg Subtype.val same
end AlgebraicCurves.Places.Proofs.Place_eq_of_forall_valuation_sub_lt_one_of_constantFieldExtension
end ProofImplementation

attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
