/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.MulActionNcardOrbitInterOrbitMulCard
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisRestrictionIndices
public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexComp
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegAlongComp
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

import Mathlib.FieldTheory.AlgebraicClosure
import Nyll.AlgebraicCurves.Places.Ramification.NcardAlgHomCompEqPreimageEqRamificationIndex
import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg

/-!
# The missing diagonal of a simultaneous fibre

Pairs of embeddings of the two factors are either restrictions from their
compositum or diagonal pairs. The rank identity proves that the two lists
are exhaustive. Counting only pairs inducing the prescribed valuation rings
turns the diagonal into the correction term.
-/

@[expose] public section

namespace AlgebraicCurve.Place

section LocalCount

variable {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
  (v : Place K F) (A : ValuationSubring Ω)
  (base : A.comap (algebraMap F Ω) = v.toValuationSubring)
  (L : Type*) [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] [Fintype (L →ₐ[F] Ω)]

include base in
private theorem sum_by_induced_place (f : (L →ₐ[F] Ω) → ℕ) (g : Place K L → ℕ)
    (compat : ∀ (w : Place K L) (σ : L →ₐ[F] Ω),
      A.comap σ.toRingHom = w.toValuationSubring → f σ = g w) :
    Fintype.card (L →ₐ[F] Ω) = Module.finrank F L ∧
    ∑ σ, f σ = ∑ w ∈ v.fiberOver L, (w.ramificationIndex F * w.inertiaDeg F) * g w := by
  classical
  let B (w : v.fiberOver L) := {σ : L →ₐ[F] Ω // A.comap σ.toRingHom = w.val.toValuationSubring}
  let forget : (Σ w, B w) → (L →ₐ[F] Ω) := fun z => z.2.val
  have distinct : Function.Injective forget := by
    rintro ⟨w, σ, hw⟩ ⟨u, τ, hu⟩ eq
    change σ = τ at eq
    subst τ
    have same : w = u := Subtype.ext (Place.ext (hw.symm.trans hu))
    subst u
    rfl
  have size (w : v.fiberOver L) :
      Fintype.card (B w) = w.val.ramificationIndex F * w.val.inertiaDeg F := by
    rw [← Nat.card_eq_fintype_card]
    apply count_over_closure w.val A
    rw [(mem_fiberOver v).mp w.property, base]
  have total : Fintype.card (Σ w, B w) = Module.finrank F L := by
    rw [Fintype.card_sigma]
    simp only [size]
    rw [Finset.sum_coe_sort (v.fiberOver L) (fun w => w.ramificationIndex F * w.inertiaDeg F)]
    exact_mod_cast sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := L) v
  have bound := card_algHom_le_finrank F L Ω
  rw [Nat.card_eq_fintype_card] at bound
  have degree := le_antisymm bound (by
    rw [← total]
    exact Fintype.card_le_of_injective forget distinct)
  let e := Equiv.ofBijective forget
    ((Fintype.bijective_iff_injective_and_card forget).mpr ⟨distinct, total.trans degree.symm⟩)
  refine ⟨degree, ?_⟩
  trans ∑ z : (Σ w, B w), g z.1.val
  · exact (Fintype.sum_equiv e _ _ fun z => (compat z.1.val z.2.val z.2.property).symm).symm
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (v.fiberOver L)]
  simp only [Finset.sum_const, Finset.card_univ, size, smul_eq_mul]

open scoped Classical in
include base in
private theorem local_factor {w : Place K L} (hw : w.restrict F = v)
    (f : (L →ₐ[F] Ω) → ℕ)
    (compat : ∀ (u : Place K L) (σ : L →ₐ[F] Ω),
      A.comap σ.toRingHom = u.toValuationSubring → f σ = if u = w then 1 else 0) :
    Fintype.card (L →ₐ[F] Ω) = Module.finrank F L ∧
    ∑ σ, f σ = w.ramificationIndex F * w.inertiaDeg F := by
  classical
  obtain ⟨size, count⟩ := sum_by_induced_place v A base L f
    (fun u => if u = w then 1 else 0) compat
  refine ⟨size, count.trans ?_⟩
  rw [Finset.sum_eq_single_of_mem w ((mem_fiberOver v).mpr hw)]
  · simp only [ite_true, mul_one]
  · intro u _ ne
    simp only [ne, ite_false, mul_zero]

end LocalCount

private theorem tower_inside (F L E M : Type*) [Field F] [Field L] [Field E] [Field M]
    [Algebra F L] [Algebra F E] [Algebra L E] [Algebra F M] [Algebra L M] [Algebra E M]
    [IsScalarTower F L M] [IsScalarTower F E M] [IsScalarTower L E M] :
    IsScalarTower F L E := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  apply (algebraMap E M).injective
  rw [← IsScalarTower.algebraMap_apply F E M, ← IsScalarTower.algebraMap_apply L E M,
    ← IsScalarTower.algebraMap_apply F L M]

/-- An overlap with the diagonal would make the first inclusion surjective. -/
private theorem disjoint_images {F L R E Ω : Type*} [Field F] [Field L] [Field R] [Field E]
    [Field Ω] [Algebra F L] [Algebra F R] [Algebra F E] [Algebra F Ω]
    [Algebra L E] [Algebra R E] [Algebra R L] [IsScalarTower F L E]
    [FiniteDimensional F L] [FiniteDimensional F E]
    (gen : Algebra.adjoin F (Set.range (algebraMap L E) ∪ Set.range (algebraMap R E)) = ⊤)
    (rank : Module.finrank F E + Module.finrank F L = Module.finrank F L * Module.finrank F R)
    (ne : Module.finrank F R ≠ 2) (σ : E →ₐ[F] Ω)
    (coincide : ∀ y : R, σ (algebraMap R E y) = σ (algebraMap L E (algebraMap R L y))) :
    False := by
  let i := IsScalarTower.toAlgHom F L E
  have onto : Function.Surjective i := by
    apply (AlgHom.range_eq_top i).mp
    apply top_unique
    rw [← gen]
    apply Algebra.adjoin_le
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨x, rfl⟩
    · exact ⟨algebraMap R L y, σ.injective (coincide y).symm⟩
  have degree := (AlgEquiv.ofBijective i ⟨i.injective, onto⟩).toLinearEquiv.finrank_eq
  apply ne
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := L))
  rw [← rank, ← degree, mul_two]

private theorem comap_restriction {K F L E Ω : Type*}
    [Field K] [Field F] [Field L] [Field E] [Field Ω] [Algebra K L] [Algebra K E]
    [Algebra F L] [Algebra F E] [Algebra F Ω] [Algebra L E]
    [IsScalarTower F L E] [IsScalarTower K L E] [Algebra.IsIntegral L E]
    {A : ValuationSubring Ω} {σ : E →ₐ[F] Ω} {W : Place K E}
    (h : A.comap σ.toRingHom = W.toValuationSubring) (w : Place K L) :
    A.comap (σ.comp (IsScalarTower.toAlgHom F L E)).toRingHom = w.toValuationSubring ↔
      W.restrict L = w := by
  change (A.comap σ.toRingHom).comap (algebraMap L E) = w.toValuationSubring ↔ _
  rw [h, ← restrict_toValuationSubring]
  exact ⟨Place.ext, congrArg Place.toValuationSubring⟩

end AlgebraicCurve.Place

open AlgebraicCurve.Place
open AlgebraicCurve in
open scoped Classical in
theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_bifiber_defect {K F F₁ F₂
  E : Type*} (M : Type*) [Field K] [Field F] [Field F₁] [Field F₂] [Field E] [Field M] [Algebra K
  F] [Algebra K F₁] [Algebra K F₂] [Algebra K E] [Algebra K M] [Algebra F F₁] [Algebra F F₂]
  [Algebra F E] [Algebra F M] [Algebra F₁ E] [Algebra F₂ E] [Algebra F₁ M] [Algebra F₂ M] [Algebra
  E M] [IsScalarTower K F F₁] [IsScalarTower K F F₂] [IsScalarTower K F E] [IsScalarTower K F M]
  [IsScalarTower K F₁ E] [IsScalarTower K F₂ E] [IsScalarTower K F₁ M] [IsScalarTower K F₂ M]
  [IsScalarTower K E M] [IsScalarTower F F₁ M] [IsScalarTower F F₂ M] [IsScalarTower F E M]
  [IsScalarTower F₁ E M] [IsScalarTower F₂ E M] [FiniteDimensional F F₁] [FiniteDimensional F F₂]
  [FiniteDimensional F E] [FiniteDimensional F₁ E] [FiniteDimensional F₂ E] [FiniteDimensional F M]
  [IsGalois F M] [Algebra F₂ F₁] [IsScalarTower F F₂ F₁] [IsScalarTower K F₂ F₁]
  [Algebra.IsIntegral F₂ F₁] (_hθ : Function.Surjective (algebraMap F₂ F₁)) (hgen : Algebra.adjoin F
  (Set.range (algebraMap F₁ E) ∪ Set.range (algebraMap F₂ E)) = ⊤) (hLD2 : Module.finrank F E +
  Module.finrank F F₁ = Module.finrank F F₁ * Module.finrank F F₂) (hn : Module.finrank F F₂ ≠ 2)
  (v : Place K F) (w₁ : Place K F₁) (w₂ : Place K F₂) (hw₁ : w₁.restrict F = v) (hw₂ : w₂.restrict
  F = v) (T : Finset (Place K E)) (hT : ∀ W, W ∈ T ↔ W.restrict F₁ = w₁ ∧ W.restrict F₂ = w₂) : ∑ W
  ∈ T, W.ramificationIndex F * W.inertiaDeg F + (if w₁.restrict F₂ = w₂ then w₁.ramificationIndex F
  * w₁.inertiaDeg F else 0) = (w₁.ramificationIndex F * w₁.inertiaDeg F) * (w₂.ramificationIndex F
  * w₂.inertiaDeg F) := by
  classical
  have : IsScalarTower F F₁ E := tower_inside F F₁ E M
  have : IsScalarTower F F₂ E := tower_inside F F₂ E M
  have : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E M
  have : Algebra.IsSeparable F F₁ := Algebra.isSeparable_tower_bot_of_isSeparable F F₁ M
  have : Algebra.IsSeparable F F₂ := Algebra.isSeparable_tower_bot_of_isSeparable F F₂ M
  let Ω := AlgebraicClosure F
  obtain ⟨A, _, _, pull⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := Ω) v.toValuationSubring.valuation
  have base : A.comap (algebraMap F Ω) = v.toValuationSubring := by
    apply ValuationSubring.ext
    intro x
    simpa only [ValuationSubring.mem_comap, ValuationSubring.valuationSubring_valuation,
      ValuationSubring.mem_toSubring] using pull x
  let : Fintype (F₁ →ₐ[F] Ω) := Fintype.ofFinite _
  let : Fintype (F₂ →ₐ[F] Ω) := Fintype.ofFinite _
  let : Fintype (E →ₐ[F] Ω) := Fintype.ofFinite _
  let left (σ : F₁ →ₐ[F] Ω) : ℕ := if A.comap σ.toRingHom = w₁.toValuationSubring then 1 else 0
  let right (σ : F₂ →ₐ[F] Ω) : ℕ := if A.comap σ.toRingHom = w₂.toValuationSubring then 1 else 0
  obtain ⟨d₁, c₁⟩ := local_factor v A base F₁ hw₁ left (by
    intro u σ h
    unfold left
    simp only [h, show u.toValuationSubring = w₁.toValuationSubring ↔ u = w₁ from
      ⟨Place.ext, congrArg Place.toValuationSubring⟩])
  obtain ⟨d₂, c₂⟩ := local_factor v A base F₂ hw₂ right (by
    intro u σ h
    unfold right
    simp only [h, show u.toValuationSubring = w₂.toValuationSubring ↔ u = w₂ from
      ⟨Place.ext, congrArg Place.toValuationSubring⟩])
  let i := IsScalarTower.toAlgHom F F₁ E
  let j := IsScalarTower.toAlgHom F F₂ E
  let θ := IsScalarTower.toAlgHom F F₂ F₁
  let pair (σ : E →ₐ[F] Ω) := (σ.comp i, σ.comp j)
  let diagonal (σ : F₁ →ₐ[F] Ω) := (σ, σ.comp θ)
  let value (p : (F₁ →ₐ[F] Ω) × (F₂ →ₐ[F] Ω)) := left p.1 * right p.2
  obtain ⟨d, count⟩ := sum_by_induced_place v A base E (fun σ => value (pair σ))
    (fun W => if W ∈ T then 1 else 0) (by
      intro W σ h
      change (if A.comap (σ.comp i).toRingHom = w₁.toValuationSubring then 1 else 0) *
        (if A.comap (σ.comp j).toRingHom = w₂.toValuationSubring then 1 else 0) = _
      unfold i j
      simp only [comap_restriction h w₁, comap_restriction h w₂, hT]
      by_cases a : W.restrict F₁ = w₁
      · simp only [a, ite_true, one_mul, true_and]
      · simp only [a, ite_false, zero_mul, false_and])
  have subset : T ⊆ v.fiberOver E := by
    intro W h
    rw [mem_fiberOver, ← restrict_restrict_eq_restrict (E := F₁), ((hT W).mp h).1, hw₁]
  have outside : ∑ σ, value (pair σ) = ∑ W ∈ T, W.ramificationIndex F * W.inertiaDeg F := by
    have cut : (v.fiberOver E).filter (· ∈ T) = T :=
      Finset.ext fun W => Finset.mem_filter.trans ⟨And.right, fun h => ⟨subset h, h⟩⟩
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, cut] at count
    exact count
  have along : ∑ σ, value (diagonal σ) =
      if w₁.restrict F₂ = w₂ then w₁.ramificationIndex F * w₁.inertiaDeg F else 0 := by
    let k : ℕ := if w₁.restrict F₂ = w₂ then 1 else 0
    trans ∑ σ, left σ * k
    · refine Finset.sum_congr rfl fun σ _ => ?_
      change left σ * right (σ.comp θ) = _
      by_cases h : A.comap σ.toRingHom = w₁.toValuationSubring
      · simp only [right, θ, comap_restriction h w₂, k]
      · simp only [left, h, ite_false, zero_mul]
    rw [← Finset.sum_mul, c₁]
    unfold k
    rw [mul_ite, mul_one, mul_zero]
  have apart (σ : E →ₐ[F] Ω) (τ : F₁ →ₐ[F] Ω) : pair σ ≠ diagonal τ := by
    intro eq
    have first : σ.comp i = τ := congrArg Prod.fst eq
    have second : σ.comp j = τ.comp θ := congrArg Prod.snd eq
    rw [← first] at second
    exact disjoint_images (R := F₂) (L := F₁) hgen hLD2 hn σ (fun y => DFunLike.congr_fun second y)
  let combine := Sum.elim pair diagonal
  have inj : Function.Injective combine := by
    rintro (σ | σ) (τ | τ) eq
    · apply congrArg Sum.inl
      apply AlgHom.ext_of_adjoin_eq_top hgen
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact DFunLike.congr_fun (show σ.comp i = τ.comp i from congrArg Prod.fst eq) x
      · exact DFunLike.congr_fun (show σ.comp j = τ.comp j from congrArg Prod.snd eq) y
    · exact (apart σ τ eq).elim
    · exact (apart τ σ eq.symm).elim
    · exact congrArg Sum.inr (congrArg Prod.fst eq)
  have bij := (Fintype.bijective_iff_injective_and_card combine).mpr
    ⟨inj, by rw [Fintype.card_sum, Fintype.card_prod, d, d₁, d₂, hLD2]⟩
  have total := Fintype.sum_equiv (Equiv.ofBijective combine bij)
    (fun z => value (combine z)) value (fun _ => rfl)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at total
  rw [← outside, ← along, ← c₁, ← c₂, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact total

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
  AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring
  AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_one
  AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul
  AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong
