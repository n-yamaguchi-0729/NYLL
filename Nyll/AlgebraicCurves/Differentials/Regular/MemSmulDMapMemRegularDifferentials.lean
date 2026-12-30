/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.Places.Restriction.OrdAlgebraMapEqOrdComapEq
import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension

/-! # Descent of integral coefficients through a change of constants -/

public section

namespace AlgebraicCurve

open KaehlerDifferential

/-- The upstairs uniformizer differential is an integral multiple of the
image of the downstairs one. Descent thus needs no division by a local unit. -/
theorem Place.mem_regularFormImage_of_map_mem
    {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
    [IsScalarTower K K' F'] [IsScalarTower K F F'] [SMulCommClass K' F F']
    [PerfectField K'] [Algebra.EssFiniteType K' F'] [IsCurveOver K' F']
    (v : Place K F) [v.DCoordGenerates] (w : Place K' F')
    (lies : w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring)
    (unramified : w.ord (algebraMap F F' v.uniformizer) = 1)
    {ω : Ω[F⁄K]} (regular : KaehlerDifferential.map K K' F F' ω ∈ w.regularFormImage) :
    ω ∈ v.regularFormImage := by
  have : w.DCoordGenerates := dCoordGenerates_of_isCurveOver w
  have : Nontrivial Ω[F'⁄K'] :=
    Module.nontrivial_of_finrank_eq_succ (IsCurveOver.finrank_kaehler (K := K') (F := F'))
  have mem : w.uniformizer ∈ w.toValuationSubring :=
    (w.mem_iff_ord_nonneg w.uniformizer_ne_zero).mpr (by rw [w.ord_uniformizer]; norm_num)
  obtain ⟨d, hd, eq⟩ := exists_mem_D_eq_smul_D_of_isCurveOver w unramified mem
  change w.dCoord = d • D K' F' (algebraMap F F' v.uniformizer) at eq
  have nz : D K' F' (algebraMap F F' v.uniformizer) ≠ 0 := by
    intro zero
    exact w.dCoord_ne_zero (eq.trans (by rw [zero, smul_zero]))
  obtain ⟨c, hc⟩ := v.exists_eq_smul_dCoord ω
  obtain ⟨a, ha, mapped⟩ := (w.mem_regularFormImage _).mp regular
  change ω = c • D K F v.uniformizer at hc
  rw [hc, LinearMap.map_smul, ← algebraMap_smul F',
    KaehlerDifferential.map_D, eq, smul_smul] at mapped
  have coeff : algebraMap F F' c = a * d := smul_left_injective F' nz mapped
  refine (v.mem_regularFormImage ω).mpr ⟨c, ?_, hc⟩
  rw [← lies, ValuationSubring.mem_comap, coeff]
  exact mul_mem ha hd

theorem exists_mem_smul_D_of_map_mem_regularDifferentials_of_constantFieldExtension
    (K F K' F' : Type*) [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [CharZero K] [Algebra.IsAlgebraic K K'] [IsAlgClosed K'] [Algebra.IsIntegral F F']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    [AlgebraicCurve.IsCurveOver K' F']
    (hfg' : ∃ x : F', Transcendental K' x ∧ FiniteDimensional (IntermediateField.adjoin K' ({x} :
      Set F')) F')
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (ω : Ω[F⁄K]) (hω : KaehlerDifferential.map K K' F F' ω ∈ AlgebraicCurve.regularDifferentials K'
      F')
    (v : AlgebraicCurve.Place K F) :
    ∃ c ∈ v.toValuationSubring, ∃ t ∈ v.toValuationSubring,
      ω = c • KaehlerDifferential.D K F t := by
  obtain ⟨x, tr, fin⟩ := hfg
  obtain ⟨y, _, finite⟩ := hfg'
  have : PerfectField K := PerfectField.ofCharZero
  have : PerfectField K' := IsAlgClosed.perfectField K'
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField tr fin
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple fin
  have : Algebra.EssFiniteType K' F' := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  obtain ⟨w, lies⟩ := Place.exists_comap_of_algebraic_constants (L := K') y
    v.toValuationSubring v.ne_top' v.algebraMap_mem'
  have order := Place.ord_algebraMap_eq_ord_of_comap_eq_of_isSeparable_of_adjoin_eq_top
    hgen v w lies v.uniformizer
  have localForm := v.mem_regularFormImage_of_map_mem (ω := ω) w lies
    (order.trans v.ord_uniformizer)
    ((w.mem_regularFormImage _).mpr (hω w))
  obtain ⟨c, hc, eq⟩ := (v.mem_regularFormImage _).mp localForm
  exact ⟨c, hc, v.uniformizer, (v.mem_iff_ord_nonneg v.uniformizer_ne_zero).mpr
    (by rw [v.ord_uniformizer]; norm_num), eq⟩

end AlgebraicCurve
