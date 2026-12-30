/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Restriction.NatCardSetOfComapEqEqDeg

import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Number fields of definition of geometric places

The residue map from a restricted place to the geometric one embeds the finite
residue field in the algebraic numbers. Its image supplies the field of definition.
-/

public section

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_intermediateField_finiteDimensional_forall_smul_eq_of_descent

open AlgebraicCurve
open scoped Pointwise

namespace AlgebraicCurve.C3Tors.Frame

theorem hfg (F : Type) [Field F] [Algebra ℚ F] [IsCurveOver ℚ F] [Algebra.EssFiniteType ℚ F] :
    ∃ s : Finset F, IntermediateField.adjoin ℚ (s : Set F) = ⊤ :=
  IntermediateField.fg_top ℚ F

theorem hgen (F Fbar : Type) [Field F] [Field Fbar] [Algebra (AlgebraicClosure ℚ) Fbar] [Algebra F
  Fbar]
    (toBar : F →+* Fbar) (halg : ∀ x : F, algebraMap F Fbar x = toBar x)
    (closure_toBar : Subfield.closure
      (Set.range (algebraMap (AlgebraicClosure ℚ) Fbar) ∪ Set.range toBar) = ⊤) :
    IntermediateField.adjoin (AlgebraicClosure ℚ) (Set.range (algebraMap F Fbar)) = ⊤ := by
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.adjoin_toSubfield, show algebraMap F Fbar = toBar from RingHom.ext halg]
  exact closure_toBar

theorem hLD (F Fbar : Type) [Field F] [Algebra ℚ F] [Field Fbar] [Algebra (AlgebraicClosure ℚ)
  Fbar] [Algebra F Fbar]
    (toBar : F →+* Fbar) (halg : ∀ x : F, algebraMap F Fbar x = toBar x)
    (linearIndependent_toBar : ∀ s : Finset F,
      LinearIndependent ℚ (fun x : s => (x : F)) →
        LinearIndependent (AlgebraicClosure ℚ) (fun x : s => toBar (x : F))) :
    ∀ (n : ℕ) (f : Fin n → F) (c : Fin n → AlgebraicClosure ℚ), LinearIndependent ℚ f →
      ∑ i, algebraMap (AlgebraicClosure ℚ) Fbar (c i) * algebraMap F Fbar (f i) = 0 → ∀ i, c i = 0
        := by
  intro n f c independent relation
  let S := (Set.finite_range f).toFinset
  have range : Set.range f = (S : Set F) := (Set.finite_range f).coe_toFinset.symm
  have lift := linearIndependent_toBar S (independent.linearIndepOn_id' range)
  let index : Fin n → S := fun i => ⟨f i, show f i ∈ (S : Set F) by
    rw [← range]
    exact Set.mem_range_self i⟩
  have inj : Function.Injective index := fun _ _ e => independent.injective (congrArg Subtype.val e)
  apply Fintype.linearIndependent_iff.mp (lift.comp index inj) c
  change ∑ i, c i • toBar (f i) = 0
  simpa only [Algebra.smul_def, halg] using relation

end AlgebraicCurve.C3Tors.Frame

noncomputable section

namespace AlgebraicCurve.C3Tors.Core

section Generic

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem smul_mem_nonunits_smul (g : SemilinearAut K F) (P : Place K F) {x : F}
    (hx : x ∈ P.toValuationSubring.nonunits) : g • x ∈ (g • P).toValuationSubring.nonunits := by
  have vanishing : P.VanishesAt x :=
    ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
  apply ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mpr
  apply (g • P).vanishesAt_iff.mpr
  rw [SemilinearAut.ord_smul]
  exact (P.vanishesAt_iff.mp vanishing).imp_left fun e => by rw [e, smul_zero]

theorem exists_sub_algebraMap_mem_nonunits [IsAlgClosed K] (P : Place K F) [Module.Finite K
  P.ResidueField]
    (y : F) (hy : y ∈ P.toValuationSubring) :
    ∃ a : K, y - algebraMap K F a ∈ P.toValuationSubring.nonunits := by
  let : P.FiniteResidue := ⟨inferInstance⟩
  exact P.exists_sub_algebraMap_mem_nonunits_of_isAlgClosed y hy

theorem algebraMap_eq_of_sub_mem_nonunits (P : Place K F) {y : F} (_hy : y ∈ P.toValuationSubring)
  {a a' : K}
    (ha : y - algebraMap K F a ∈ P.toValuationSubring.nonunits)
    (ha' : y - algebraMap K F a' ∈ P.toValuationSubring.nonunits) : a = a' := by
  have same (b : K) (hb : y - algebraMap K F b ∈ P.toValuationSubring.nonunits) :
      P.evalAt y = b := by
    have van : P.VanishesAt (y - algebraMap K F b) :=
      ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hb
    exact (P.evalAt_congr _hy (P.algebraMap_mem' b) (P.vanishesAt_iff.mp van)).trans
      (P.evalAt_algebraMap b)
  exact (same a ha).symm.trans (same a' ha')

end Generic

section Frame

variable (F : Type) [Field F] [Algebra ℚ F] [IsCurveOver ℚ F] [Algebra.EssFiniteType ℚ F]
  (Fbar : Type) [Field Fbar] [Algebra (AlgebraicClosure ℚ) Fbar]
  [IsCurveOver (AlgebraicClosure ℚ) Fbar] [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar]
  [Algebra F Fbar] [Algebra ℚ Fbar] [IsScalarTower ℚ F Fbar] [IsScalarTower ℚ (AlgebraicClosure ℚ)
    Fbar]

omit [IsCurveOver ℚ F] [Algebra.EssFiniteType ℚ F]
  [IsCurveOver (AlgebraicClosure ℚ) Fbar]
  [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar] in
theorem isIntegral_of_closure (toBar : F →+* Fbar) (halg : ∀ x, algebraMap F Fbar x = toBar x)
    (closure_toBar : Subfield.closure
      (Set.range (algebraMap (AlgebraicClosure ℚ) Fbar) ∪ Set.range toBar) = ⊤) :
    Algebra.IsIntegral F Fbar := by
  let A := algebraicClosure F Fbar
  have all : Subfield.closure
      (Set.range (algebraMap (AlgebraicClosure ℚ) Fbar) ∪ Set.range toBar) ≤ A.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    · apply mem_algebraicClosure_iff.mpr
      exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom
        (IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) Fbar)).tower_top (L := F)
    · rw [← halg]
      exact A.algebraMap_mem x
  rw [closure_toBar] at all
  exact ⟨fun x => (mem_algebraicClosure_iff.mp (all (Subfield.mem_top x))).isIntegral⟩

variable [Algebra.IsIntegral F Fbar]

/-- The place obtained by restricting the constants to the rationals. -/
@[expose] def overQ (P : Place (AlgebraicClosure ℚ) Fbar) : Place ℚ Fbar :=
  P.forgetConstants

omit [IsCurveOver (AlgebraicClosure ℚ) Fbar] [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar] in
@[scoped simp] theorem overQ_toValuationSubring (P : Place (AlgebraicClosure ℚ) Fbar) :
    (overQ Fbar P).toValuationSubring = P.toValuationSubring := rfl
omit [IsCurveOver ℚ F] [Algebra.EssFiniteType ℚ F]
  [IsCurveOver (AlgebraicClosure ℚ) Fbar]
  [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar] in
theorem restrict_smul_eq (g : SemilinearAut (AlgebraicClosure ℚ) Fbar) (hg : ∀ x : F, g •
  algebraMap F Fbar x = algebraMap F Fbar x)
    (P : Place (AlgebraicClosure ℚ) Fbar) :
    (g • P).toValuationSubring.comap (algebraMap F Fbar) = ((overQ Fbar P).restrict
      F).toValuationSubring := by
  apply ValuationSubring.ext
  intro f
  change algebraMap F Fbar f ∈ (g • P).toValuationSubring ↔
    algebraMap F Fbar f ∈ P.toValuationSubring
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    show g⁻¹ • algebraMap F Fbar f = algebraMap F Fbar f from inv_smul_eq_iff.mpr (hg f).symm]

omit [Algebra.EssFiniteType ℚ F] [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar] in
theorem exists_intermediateField_forall_exists_mem (P : Place (AlgebraicClosure ℚ) Fbar) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      ∀ f : F, f ∈ ((overQ Fbar P).restrict F).toValuationSubring →
        ∃ a : AlgebraicClosure ℚ, a ∈ L ∧
          algebraMap F Fbar f - algebraMap (AlgebraicClosure ℚ) Fbar a ∈
            P.toValuationSubring.nonunits := by
  let W := overQ Fbar P
  let v := W.restrict F
  let : Module.Finite ℚ v.ResidueField := IsCurveOver.finiteResidue v
  let : Module.Finite (AlgebraicClosure ℚ) P.ResidueField := IsCurveOver.finiteResidue P
  let ρ : v.ResidueField →ₐ[ℚ] AlgebraicClosure ℚ :=
    (P.residueConstants.symm.toRingEquiv.toRingHom.comp (W.restrictResidueMap F)).toRatAlgHom
  refine ⟨ρ.fieldRange, ρ.toLinearMap.finiteDimensional_range, ?_⟩
  intro f hf
  let a : v.toValuationSubring := ⟨f, hf⟩
  let b := IsLocalRing.residue _ a
  refine ⟨ρ b, AlgHom.mem_fieldRange.mpr ⟨b, rfl⟩, ?_⟩
  have zero : (show P.toValuationSubring from W.restrictInclusion F a) -
      algebraMap (AlgebraicClosure ℚ) P.toValuationSubring
      (ρ b) ∈ IsLocalRing.maximalIdeal P.toValuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact (W.restrictResidueMap_residue (F := F) a).symm.trans
      (P.residueConstants.apply_symm_apply (W.restrictResidueMap F b)).symm
  exact ValuationSubring.coe_mem_nonunits_iff.mpr zero

omit [Algebra.EssFiniteType ℚ F]
  [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar] in
theorem main
    (toBar : F →+* Fbar) (halg : ∀ x, algebraMap F Fbar x = toBar x)
    (gal : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* SemilinearAut (AlgebraicClosure ℚ) Fbar)
    (baseAut_gal : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      SemilinearAut.baseAut (gal σ) = (σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ))
    (gal_smul_toBar : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : F), gal σ • toBar x
      = toBar x)
    (hfg : ∃ s : Finset F, IntermediateField.adjoin ℚ (s : Set F) = ⊤)
    (hgen : IntermediateField.adjoin (AlgebraicClosure ℚ) (Set.range (algebraMap F Fbar)) = ⊤)
    (hLD : ∀ (n : ℕ) (f : Fin n → F) (c : Fin n → AlgebraicClosure ℚ), LinearIndependent ℚ f →
      ∑ i, algebraMap (AlgebraicClosure ℚ) Fbar (c i) * algebraMap F Fbar (f i) = 0 → ∀ i, c i = 0)
    (P : Place (AlgebraicClosure ℚ) Fbar) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ y ∈ L, σ y = y) → gal σ • P = P := by
  let v := (overQ Fbar P).restrict F
  have unique := (Place.natCard_setOf_comap_eq_eq_deg_of_linearDisjoint
    (K := AlgebraicClosure ℚ) (F := Fbar) hfg hgen hLD v).2.2
  obtain ⟨L, finite, representatives⟩ := exists_intermediateField_forall_exists_mem F Fbar P
  refine ⟨L, finite, ?_⟩
  intro σ fixes
  have base (x : F) : gal σ • algebraMap F Fbar x = algebraMap F Fbar x := by
    rw [halg]
    exact gal_smul_toBar σ x
  apply Eq.symm
  apply unique _ _ rfl (restrict_smul_eq F Fbar _ base P)
  intro f hf a value
  obtain ⟨c, hc, ec⟩ := representatives f hf
  have same := algebraMap_eq_of_sub_mem_nonunits P (y := algebraMap F Fbar f) hf value ec
  subst a
  have transported := smul_mem_nonunits_smul (gal σ) P ec
  rw [smul_sub, base, SemilinearAut.smul_algebraMap, baseAut_gal] at transported
  change algebraMap F Fbar f - algebraMap (AlgebraicClosure ℚ) Fbar (σ c) ∈ _ at transported
  rwa [fixes c hc] at transported

end Frame
end AlgebraicCurve.C3Tors.Core
end

open AlgebraicCurve.C3Tors in
theorem
  _root_.AlgebraicCurve.Place.exists_intermediateField_finiteDimensional_forall_smul_eq_of_descent
    (F : Type) [Field F] [Algebra ℚ F] [IsCurveOver ℚ F] [Algebra.EssFiniteType ℚ F]
    (Fbar : Type) [Field Fbar] [Algebra (AlgebraicClosure ℚ) Fbar]
    [IsCurveOver (AlgebraicClosure ℚ) Fbar] [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar]
    (toBar : F →+* Fbar)
    (toBar_algebraMap : ∀ r : ℚ,
      toBar (algebraMap ℚ F r) = algebraMap (AlgebraicClosure ℚ) Fbar (algebraMap ℚ
        (AlgebraicClosure ℚ) r))
    (closure_toBar : Subfield.closure
      (Set.range (algebraMap (AlgebraicClosure ℚ) Fbar) ∪ Set.range toBar) = ⊤)
    (linearIndependent_toBar : ∀ s : Finset F,
      LinearIndependent ℚ (fun x : s => (x : F)) →
        LinearIndependent (AlgebraicClosure ℚ) (fun x : s => toBar (x : F)))
    (gal : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* SemilinearAut (AlgebraicClosure ℚ) Fbar)
    (baseAut_gal : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      SemilinearAut.baseAut (gal σ) = (σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ))
    (gal_smul_toBar : ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : F), gal σ • toBar x
      = toBar x)
    (P : Place (AlgebraicClosure ℚ) Fbar) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ y ∈ L, σ y = y) → gal σ • P = P := by
  let : Algebra F Fbar := toBar.toAlgebra
  let : Algebra ℚ Fbar := ((algebraMap (AlgebraicClosure ℚ) Fbar).comp
    (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) Fbar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ F Fbar := IsScalarTower.of_algebraMap_eq fun r => (toBar_algebraMap r).symm
  have : Algebra.IsIntegral F Fbar := Core.isIntegral_of_closure F Fbar toBar (fun _ => rfl)
    closure_toBar
  refine Core.main F Fbar toBar (fun _ => rfl) gal baseAut_gal gal_smul_toBar ?_ ?_ ?_ P
  · exact Frame.hfg F
  · exact Frame.hgen F Fbar toBar (fun _ => rfl) closure_toBar
  · exact Frame.hLD F Fbar toBar (fun _ => rfl) linearIndependent_toBar

end Place_exists_intermediateField_finiteDimensional_forall_smul_eq_of_descent
end AlgebraicCurves.Places.Proofs
