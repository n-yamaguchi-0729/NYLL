/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
import Nyll.AlgebraicCurves.Differentials.Logarithmic.DlogMemRegularDifferentials
import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
import Nyll.AlgebraicCurves.Differentials.Residues.MemPolarDifferentialsHasSimpleResidue
import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
import Nyll.AlgebraicCurves.FunctionFields.IsRegularAtMapIsRegularAt
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.FunctionFields.Constants.DerivationConstantExtensionMapMem
import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Evaluating principal divisors on regular forms

Test the differential identity against derivations of the larger constant
field. A lift of such a derivation gives a logarithmic factor. Its product
with the original form has at most simple poles, so the assertion follows
by prescribing its residues at the marked places.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential
open AlgebraicCurves.Differentials.Proofs.Dlog_mem_regularDifferentials_of_forall_dvd_ord.P2mWs11R5
  (dlog_zpow)

namespace Place

section

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E]
    [Algebra E L] [Algebra K L] [IsAlgClosed E] [IsCurveOver E L]
    (v : Place E L)

private theorem residue_value {f : L} (hf : f ∈ v.toValuationSubring) :
    v.HasValue f (v.evalAt f) :=
  ⟨hf, (v.algebraMap_evalAt
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)) hf).symm⟩

private theorem parameter_multiple {f : L} (hf : f ∈ v.toValuationSubring) :
    v.HasValue (v.uniformizer * f) 0 := by
  have zero : v.HasValue v.uniformizer 0 := by
    rw [v.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, v.vanishesAt_iff]
    exact Or.inr (by rw [v.ord_uniformizer]; exact zero_lt_one)
  simpa only [zero_mul] using zero.mul (v.residue_value hf)

variable (θ : Derivation K L L)
    (preserve : ∀ f ∈ v.toValuationSubring, θ f ∈ v.toValuationSubring)

omit [Algebra K E] in
include preserve in
private theorem log_value {g : L} (hg : g ≠ 0) :
    v.HasValue (v.uniformizer * θ.liftKaehlerDifferential (dlog K g))
      ((v.ord g : E) * v.evalAt (θ v.uniformizer)) := by
  obtain ⟨u, fact⟩ := v.exists_unit_mul_zpow hg v.irreducible_mk_uniformizer
  let a : L := ((u : v.toValuationSubring) : L)
  have factor : g = a * v.uniformizer ^ v.ord g := fact
  have na : a ≠ 0 := fun h => hg (factor.trans (by rw [h, zero_mul]))
  have inv : a⁻¹ ∈ v.toValuationSubring := v.integral_iff_order.mpr (by
    rw [v.ord_inv, show v.ord a = 0 from v.ord_coe_unit u, neg_zero])
  have split : dlog K g = dlog K a + v.ord g • dlog K v.uniformizer := by
    rw [← dlog_zpow _ v.uniformizer_ne_zero, ← dlog_mul na
      (zpow_ne_zero _ v.uniformizer_ne_zero), ← factor]
  have first := v.parameter_multiple (mul_mem inv (preserve a (u : v.toValuationSubring).property))
  have second := (v.hasValue_algebraMap (v.ord g : E)).mul
    (v.residue_value (preserve _ v.uniformizer_mem_toValuationSubring))
  rw [map_intCast] at second
  have cancel : v.uniformizer * ((v.ord g : L) * (v.uniformizer⁻¹ * θ v.uniformizer)) =
      (v.ord g : L) * θ v.uniformizer := by
    rw [mul_left_comm, ← mul_assoc v.uniformizer,
      mul_inv_cancel₀ v.uniformizer_ne_zero, one_mul]
  rw [split, map_add, map_zsmul]
  simp only [dlog, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul, zsmul_eq_mul, mul_add, cancel]
  simpa only [zero_add] using first.add second

include preserve in
private theorem horizontal_value [Algebra.EssFiniteType E L] [v.DCoordGenerates]
    (δ : Derivation K E E) (base : ∀ b, θ (algebraMap E L b) = algebraMap E L (δ b))
    {z : L} {a : E} (constant : θ z = 0)
    (small : v.toValuationSubring.valuation (z - algebraMap E L a) < 1) :
    v.HasValue z a ∧
      v.evalAt (θ v.uniformizer) * v.evalAt (v.differentialCoeff (D E L z)) = -δ a := by
  have mem := (v.toValuationSubring.valuation_le_one_iff _).mp small.le
  have van : v.VanishesAt (z - algebraMap E L a) :=
    ⟨mem, (ValuationSubring.valuation_lt_one_iff _ _).mpr small⟩
  refine ⟨(v.hasValue_iff_vanishesAt_sub _ _).mpr van, ?_⟩
  obtain ⟨h, cut⟩ := van
  rw [v.irreducible_mk_uniformizer.maximalIdeal_eq, Ideal.mem_span_singleton] at cut
  obtain ⟨s, eq⟩ := cut
  have expansion : z = v.uniformizer * (s : L) + algebraMap E L a :=
    sub_eq_iff_eq_add.mp (congrArg Subtype.val eq)
  let c := v.differentialCoeff (D E L (s : L))
  have dc : v.differentialCoeff (D E L z) = v.uniformizer * c + (s : L) := by
    rw [expansion, map_add, Derivation.map_algebraMap, add_zero, Derivation.leibniz,
      v.differentialCoeff_add, v.differentialCoeff_smul, v.differentialCoeff_smul,
      ← v.dCoord_eq, v.differentialCoeff_dCoord, mul_one]
  have hc : c ∈ v.toValuationSubring := v.differentialCoeff_D_mem_of_mem s.property
  have dx : v.HasValue (v.differentialCoeff (D E L z)) (v.evalAt s) := by
    rw [dc]
    simpa only [zero_add] using (v.parameter_multiple hc).add (v.residue_value s.property)
  have derivative := (v.parameter_multiple (preserve _ s.property)).add
    ((v.residue_value s.property).mul
      (v.residue_value (preserve _ v.uniformizer_mem_toValuationSubring)))
  have eqzero := derivative.add (v.hasValue_algebraMap (δ a))
  rw [expansion, map_add, base, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at constant
  rw [constant, zero_add] at eqzero
  have coeff := (v.residue_value dx.mem).unique dx
  rw [coeff, mul_comm]
  exact eq_neg_of_add_eq_zero_left (eqzero.unique v.hasValue_zero)

end
end Place

theorem Differential.sum_ord_smul_pullbackAlong_eq_zero
    (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    [IsCurveOver K F] [IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (g : FE) (hg : g ≠ 0)
    (S : Finset (Place E FE)) (y : Place E FE → (F →ₐ[K] E))
    (hS : ∀ P ∈ S, ∀ f : F,
      P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (y P f)) < 1)
    (hrat : ∀ P : Place E FE, P ∉ S → P.ord g ≠ 0 →
      ∃ f : F, algebraMap F FE f ∉ P.toValuationSubring)
    (ω : Ω[F⁄K]) (hω : ω ∈ regularDifferentials K F) :
    ∑ P ∈ S, (P.ord g) • Differential.pullbackAlong (y P) ω = 0 := by
  have : SMulCommClass E F FE := ⟨fun _ _ _ => by simp only [Algebra.smul_def]; ring⟩
  have : Algebra.EssFiniteType K F := hfg.elim fun _ h =>
    essFiniteType_of_finiteDimensional_adjoin_simple h.2
  have : Algebra.EssFiniteType E FE := hfgE.elim fun _ h =>
    essFiniteType_of_finiteDimensional_adjoin_simple h.2
  have : ∀ v : Place E FE, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : HasCanonicalDivisor (K := E) (F := FE) := hasCanonicalDivisor_of_isCurveOver
  let η := KaehlerDifferential.map K E F FE ω
  have regular (v : Place E FE) : v.IsRegularAt η :=
    isRegularAt_map_of_forall_isRegularAt_of_constantFieldExtension_of_isAlgClosed
      K F E FE hfg hfgE hgen ∅ ω (fun w _ => hω w) v
      (fun ⟨w, hw, _⟩ => Set.notMem_empty w hw)
  let b := fun v : Place E FE => v.differentialCoeff η
  have integral (v : Place E FE) : b v ∈ v.toValuationSubring := by
    obtain ⟨c, hc, eq⟩ := regular v
    unfold b
    rw [v.differentialCoeff_unique eq]
    exact hc
  refine (Module.forall_dual_apply_eq_zero_iff E _).mp fun dual => ?_
  let δ := dual.compDer (D K E)
  obtain ⟨θ, killed, base, preserve⟩ :=
    exists_derivation_constantFieldExtension_map_mem K F E FE hfg hfgE hgen δ
  let t := fun v : Place E FE => v.evalAt (θ v.uniformizer)
  let r := fun v : Place E FE => (v.ord g : E) * t v * v.evalAt (b v)
  let logFactor := θ.liftKaehlerDifferential (dlog K g)
  have residues (v : Place E FE) : v.HasSimpleResidue (logFactor • η) (r v) := by
    refine ⟨logFactor * b v, ?_, ?_⟩
    · rw [mul_smul, show b v • v.dCoord = η from v.differentialCoeff_smul_dCoord η]
    · rw [← mul_assoc]
      exact (v.log_value θ (preserve v) hg).mul (v.residue_value (integral v))
  obtain ⟨x, hx, finite⟩ := hfg
  have : FiniteDimensional (IntermediateField.adjoin K {x}) F := finite
  have polar : logFactor • η ∈ polarDifferentials E FE S := by
    intro v
    refine ⟨fun off => ?_, fun _ => (residues v).hasSimplePoleAt⟩
    have zero : r v = 0 := by
      by_cases ord : v.ord g = 0
      · simp only [r, ord, Int.cast_zero, zero_mul]
      have constants (c : K) : algebraMap F FE (algebraMap K F c) ∈ v.toValuationSubring := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K E FE]
        exact v.algebraMap_mem' _
      obtain ⟨w, restrict⟩ := Place.exists_toValuationSubring_eq_comap_ringHom_of_finiteDimensional
        (K := K) x (algebraMap F FE) v.toValuationSubring constants (hrat v off ord)
      obtain ⟨u, _, orders, unique⟩ :=
        Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed K F E FE
          ⟨x, hx, finite⟩ hfgE hgen w
      have order : v.ord (algebraMap F FE w.uniformizer) = 1 := by
        rw [unique v restrict.symm, orders, w.ord_uniformizer]
      have fact := v.log_value θ (preserve v) ((map_ne_zero (algebraMap F FE)).mpr
        w.uniformizer_ne_zero)
      rw [order, Int.cast_one, one_mul, dlog, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, killed, smul_zero, mul_zero] at fact
      have zeroT : t v = 0 := fact.unique v.hasValue_zero
      unfold r
      rw [zeroT, mul_zero, zero_mul]
    exact (zero ▸ residues v : v.HasSimpleResidue (logFactor • η) 0).regular
  have sum := sum_eq_zero_of_forall_hasSimpleResidue_of_mem_polarDifferentials
    S _ polar r (fun v _ => residues v)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin K {x}) F := inferInstance
  obtain ⟨a, eq⟩ := (exists_unique_smul_D_of_transcendental K x hx ω).exists
  have terms (v : Place E FE) (hv : v ∈ S) :
      dual (v.ord g • Differential.pullbackAlong (y v) ω) = -r v := by
    have localData (f : F) :=
      v.horizontal_value θ (preserve v) δ base (killed f) (hS v hv f)
    have coeff : b v = algebraMap F FE a * v.differentialCoeff (D E FE (algebraMap F FE x)) := by
      unfold b η
      rw [eq, map_smul, KaehlerDifferential.map_D, ← algebraMap_smul FE, v.differentialCoeff_smul]
    have evalA := (localData a).1
    have evalX := v.residue_value (v.differentialCoeff_D_mem_of_mem (localData x).1.mem)
    have val : v.evalAt (b v) = y v a *
      v.evalAt (v.differentialCoeff (D E FE (algebraMap F FE x))) :=
      (v.residue_value (integral v)).unique (by rw [coeff]; exact evalA.mul evalX)
    have horizontal : t v * v.evalAt (v.differentialCoeff (D E FE (algebraMap F FE x))) =
        -dual (D K E (y v x)) := (localData x).2
    rw [eq, Differential.pullbackAlong_smul, Differential.pullbackAlong_D, map_zsmul,
      map_smul, smul_eq_mul, zsmul_eq_mul]
    unfold r
    rw [val]
    linear_combination (v.ord g : E) * (y v a) * horizontal
  rw [map_sum, Finset.sum_congr rfl terms, Finset.sum_neg_distrib, sum, neg_zero]

end AlgebraicCurve
