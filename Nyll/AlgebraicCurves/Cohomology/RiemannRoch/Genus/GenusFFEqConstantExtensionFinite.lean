/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqConstantExtensionFiniteDimensional
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantSeparatingParameter
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantFieldDegreeFormula
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Finite.Basic

/-! # Genus over an algebraically closed enlargement of a finite field

Use the relative algebraic closure of the finite field in the target constants
as an intermediate ground field. The algebraic step uses the cofinal divisor
comparison. The remaining step is between algebraically closed fields.
-/

public section

namespace AlgebraicCurve

open AlgebraicCurves.FunctionFields.Proofs
open LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic

/-- A finite subfield of an extension of an algebraically closed field lies
inside the given closed field. -/
private theorem factor_finite (k K E : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (f : k →+* E) :
    ∃ i : k →+* K, ∀ x, algebraMap K E (i x) = f x := by
  let : Fintype k := Fintype.ofFinite _
  let A := algebraicClosure K E
  have inside (x : k) : f x ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    rcases eq_or_ne x 0 with h | h
    · rw [h, map_zero]
      exact isIntegral_zero.isAlgebraic
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow (Nat.sub_pos_of_lt (show 1 < Fintype.card k from Fintype.one_lt_card))
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x h, map_one]
    exact isIntegral_one
  let g := f.codRestrict A.toSubring inside
  let e := RingEquiv.ofBijective (algebraMap K A) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toRingHom.comp g, fun x => ?_⟩
  exact congrArg (fun z : A => z.val) (e.apply_symm_apply (g x))

/-- Reverse the two generating fields when the constants are algebraic. -/
private theorem generated_over_original {k L T E : Type*} [Field k] [Field L]
    [Field T] [Field E] [Algebra k L] [Algebra k T] [Algebra k E]
    [Algebra T E] [Algebra L E] [IsScalarTower k L E] [IsScalarTower k T E]
    [Algebra.IsAlgebraic k L]
    (gen : IntermediateField.adjoin L (Set.range (algebraMap T E)) = ⊤) :
    Algebra.IsIntegral T E ∧ Algebra.adjoin T (Set.range (algebraMap L E)) = ⊤ := by
  let B := IntermediateField.adjoin T (Set.range (algebraMap L E))
  let U : IntermediateField L E :=
    { B.toSubfield with algebraMap_mem' := fun x => IntermediateField.subset_adjoin T _ ⟨x, rfl⟩ }
  have full : B = ⊤ := by
    have le : (⊤ : IntermediateField L E) ≤ U := by
      rw [← gen, IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      exact B.algebraMap_mem x
    exact top_unique fun x _ => le (show x ∈
      (⊤ : IntermediateField L E) from IntermediateField.mem_top)
  have alg : ∀ x ∈ Set.range (algebraMap L E), IsAlgebraic T x := by
    rintro _ ⟨x, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := k) x).algHom
      (IsScalarTower.toAlgHom k L E)).tower_top (L := T)
  have le : B ≤ algebraicClosure T E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => mem_algebraicClosure_iff.mpr (alg _ hx)
  rw [full] at le
  have : Algebra.IsAlgebraic T E :=
    ⟨fun _ => mem_algebraicClosure_iff.mp (le IntermediateField.mem_top)⟩
  exact ⟨inferInstance, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic alg).mp full⟩

theorem genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed
    (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F)
    (_hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (hC : AlgebraicCurve.ConstantsAreBase k F₀) :
    AlgebraicCurve.genusFF K F = AlgebraicCurve.genusFF k F₀ := by
  classical
  clear _hφ φ
  obtain ⟨i, compat⟩ := factor_finite k K F ((algebraMap F₀ F).comp (algebraMap k F₀))
  let : Algebra k K := i.toAlgebra
  let : Algebra k F := ((algebraMap F₀ F).comp (algebraMap k F₀)).toAlgebra
  have : IsScalarTower k F₀ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun x => (compat x).symm
  let Ω := algebraicClosure k K
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply k K F x
  let M := IntermediateField.adjoin Ω (Set.range (algebraMap F₀ F))
  let j := (algebraMap F₀ F).codRestrict M.toSubring
    (fun a => IntermediateField.subset_adjoin Ω _ ⟨a, rfl⟩)
  let : Algebra F₀ M := j.toAlgebra
  have : IsScalarTower F₀ M F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra k M := ((algebraMap F₀ M).comp (algebraMap k F₀)).toAlgebra
  have : IsScalarTower k F₀ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Ω M := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply k Ω F x)
  have generated : IntermediateField.adjoin Ω (Set.range (algebraMap F₀ M)) = ⊤ := by
    apply IntermediateField.map_injective M.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  obtain ⟨integral, full⟩ := generated_over_original (k := k) generated
  have : Algebra.EssFiniteType k F₀ := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨t, tr, finite, sep⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := F₀)
  have dim := (finite_separable_adjoin_constantBaseChange (K := k) t generated).1
  have trans : Transcendental Ω (algebraMap F₀ M t) := by
    intro h
    exact ((transcendental_algebraMap_iff (algebraMap F₀ M).injective).mpr tr)
      (isIntegral_trans (R := k) _ h.isIntegral).isAlgebraic
  have : IsCurveOver Ω M := isCurveOver_of_transcendental_of_perfectField trans dim
  have closed := LdCab.mem_range_of_isAlgebraic hC
  have law := constantFieldDegreeFormula_of_isConstantFieldExtension_of_isCurveOver full closed
  have first := genusFF_eq_of_separable_constants_of_degree full closed
    (fun D => ConstantFieldDegreeFormula.degree_pullbackConstants D)
  have fg := (finite_separable_adjoin_constantBaseChange (K := k) t hgen).1
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple fg
  obtain ⟨s, hs, fd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have last : IntermediateField.adjoin K (Set.range (algebraMap M F)) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F₀ M x, rfl⟩
  exact (genusFF_eq_of_constantFieldExtension_of_isAlgClosed Ω M K F
    ⟨_, trans, dim⟩ ⟨s, hs, fd⟩ last).trans first

end AlgebraicCurve
