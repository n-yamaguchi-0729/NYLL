/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ForgetConstantsRestrictEq
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqComapToValuationSubringEq
public import Nyll.AlgebraicCurves.Places.Residue.ResidueFieldEqCompositum
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-!
# Rational places under separable algebraic extension of constants

A rational place detects all algebraic constants by evaluation. This permits
prolongation by the unramified constant extension theorem. In the residue
compositum the entire contribution of the original residue field already
lies in the new constants, which proves rationality upstairs.
-/

@[expose] public section

universe u₀ uL uF

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_existsUnique_forall_mem_iff_adjoin_sup_of_isAlgebraic_of_forall_exists_sub_mem

open IsLocalRing AlgebraicCurve

open _root_.AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum.AlgebraicCurve.Place
open ResidueCompositumAux

private theorem constants_of_rational {K E : Type*} [Field K] [Field E] [Algebra K E]
    (v : Place K E) (rat : v.IsRational) (y : E) (hy : IsAlgebraic K y) :
    y ∈ (algebraMap K E).range := by
  refine ⟨v.evalAt y, ?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  by_contra nz
  have diff := v.sub_evalAt_mem_maximalIdeal rat (mem_of_isIntegral v hy.isIntegral)
  exact (mem_maximalIdeal _).mp diff
    (isUnit_of_isIntegral v (hy.isIntegral.sub isIntegral_algebraMap) nz)

/-- A rational place has exactly one prolongation to a compositum with
separable algebraic constants. Its residue field is the larger constant field. -/
theorem unique_rational_prolongation
    {K L E F : Type*} [Field K] [Field L] [Field E] [Field F]
    [Algebra K L] [Algebra K E] [Algebra K F] [Algebra L F] [Algebra E F]
    [IsScalarTower K E F] [IsScalarTower K L F]
    [Algebra.IsAlgebraic K L] [Algebra.IsSeparable K L]
    (gen : IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤)
    (rev : IntermediateField.adjoin L (Set.range (algebraMap E F)) = ⊤)
    (V : ValuationSubring E) [IsDiscreteValuationRing V]
    (base : ∀ a : K, algebraMap K E a ∈ V)
    (rational : ∀ x : V, ∃ a : K,
      x - ⟨algebraMap K E a, base a⟩ ∈ maximalIdeal V) :
    (∃! P : Place L F, ∀ f : E, algebraMap E F f ∈ P.toValuationSubring ↔ f ∈ V) ∧
    (∀ P : Place L F, (∀ f : E, algebraMap E F f ∈ P.toValuationSubring ↔ f ∈ V) →
      P.IsRational) := by
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible V
  have proper : V ≠ ⊤ :=
    V.ne_top_of_mem_nonunits (V.coe_mem_nonunits_iff.mpr
      ((mem_maximalIdeal π).mpr irr.not_isUnit)) (fun eq => irr.ne_zero (Subtype.ext eq))
  let v : Place K E := ⟨V, base, proper, inferInstance⟩
  have rat : v.IsRational := by
    intro r
    obtain ⟨x, rfl⟩ := residue_surjective (R := V) r
    obtain ⟨a, eq⟩ := rational x
    have zero := (residue_eq_zero_iff _).mpr eq
    rw [map_sub, sub_eq_zero] at zero
    exact ⟨a, zero.symm⟩
  have integral : ∀ x ∈ Set.range (algebraMap L F), IsIntegral E x := by
    rintro _ ⟨a, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
      (IsScalarTower.toAlgHom K L F)).isIntegral.tower_top
  have generate := (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x hx => (integral x hx).isAlgebraic)).mp gen
  have : Algebra.IsIntegral E F := by
    constructor
    intro z
    apply (Subalgebra.isIntegral_iff _).mp (Algebra.IsIntegral.adjoin integral) z
    rw [generate]
    exact Algebra.mem_top
  obtain ⟨W, over⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    (K := K) (K' := L) (F := E) (F' := F) (M := E) generate (constants_of_rational v rat) v
  have comap : W.toValuationSubring.comap (algebraMap E F) = V :=
    congrArg Place.toValuationSubring over
  have unique (P : Place L F) (h : ∀ f : E, algebraMap E F f ∈ P.toValuationSubring ↔ f ∈ V) :
      P = W := Place.eq_of_comap_toValuationSubring_eq_of_isRational rev v rat P W
    (SetLike.ext h) comap
  refine ⟨⟨W, SetLike.ext_iff.mp comap, unique⟩, fun P h => ?_⟩
  rw [unique P h]
  let w := W.forgetConstants (K := K)
  have below : (w.restrict E).IsRational := by
    unfold w
    rw [over]
    exact rat
  have all := Place.residueField_eq_compositum_of_isConstantFieldExtension
    (K := K) (F := E) generate W
  have trivial : (⊤ : IntermediateField L W.ResidueField) ≤ ⊥ := by
    rw [← all]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨r, rfl⟩
    obtain ⟨a, rfl⟩ := below r
    refine IntermediateField.mem_bot.mpr ⟨algebraMap K L a, ?_⟩
    have eq := w.restrictResidueMap_residue (F := E)
      (algebraMap K (w.restrict E).toValuationSubring a)
    rw [w.restrictInclusion_constants] at eq
    refine Eq.trans ?_ eq.symm
    exact congrArg (residue W.toValuationSubring)
      (show algebraMap L W.toValuationSubring (algebraMap K L a) =
          algebraMap K w.toValuationSubring a from
        Subtype.ext (IsScalarTower.algebraMap_apply K L F a).symm)
  exact fun _ => IntermediateField.mem_bot.mp (trivial IntermediateField.mem_top)

private theorem generate_both {k L F : Type*} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
    (E : IntermediateField k F)
    (gen : IntermediateField.adjoin k (Set.range (algebraMap L F)) ⊔ E = ⊤) :
    IntermediateField.adjoin E (Set.range (algebraMap L F)) = ⊤ ∧
    IntermediateField.adjoin L (Set.range (algebraMap E F)) = ⊤ := by
  constructor
  · apply top_unique
    let A := IntermediateField.adjoin E (Set.range (algebraMap L F))
    have cover : ⊤ ≤ A.restrictScalars k := by
      rw [← gen]
      apply sup_le
      · exact IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)
      · exact fun x hx => A.algebraMap_mem (⟨x, hx⟩ : E)
    exact fun x _ => cover IntermediateField.mem_top
  · apply top_unique
    let B := IntermediateField.adjoin L (Set.range (algebraMap E F))
    have cover : ⊤ ≤ B.restrictScalars k := by
      rw [← gen]
      refine sup_le (IntermediateField.adjoin_le_iff.mpr ?_) ?_
      · rintro _ ⟨a, rfl⟩
        exact B.algebraMap_mem a
      · exact fun x hx => IntermediateField.subset_adjoin L _ ⟨(⟨x, hx⟩ : E), rfl⟩
    exact fun x _ => cover IntermediateField.mem_top

theorem KFRatExt.ratext_subfield
    {k : Type u₀} {F : Type uF} [Field k] [CharZero k] [Field F] [Algebra k F]
    (K₁ L F₀ : IntermediateField k F) (hK₁L : K₁ ≤ L) (hgen : L ⊔ F₀ = ⊤)
    (halg : ∀ x : ↥L, IsAlgebraic ↥K₁ (x : F))
    (V₁ : ValuationSubring ↥(K₁ ⊔ F₀))
    (hK₁V : ∀ x : ↥K₁, (⟨(x : F), (le_sup_left : K₁ ≤ K₁ ⊔ F₀) x.property⟩ : ↥(K₁ ⊔ F₀)) ∈ V₁)
    [IsDiscreteValuationRing ↥V₁]
    (hrat : ∀ v : ↥V₁, ∃ x : ↥K₁,
      v - ⟨⟨(x : F), (le_sup_left : K₁ ≤ K₁ ⊔ F₀) x.property⟩, hK₁V x⟩ ∈ maximalIdeal ↥V₁) :
    (∃! P : Place ↥L F, ∀ f : ↥(K₁ ⊔ F₀), (f : F) ∈ P.toValuationSubring ↔ f ∈ V₁) ∧
    (∀ P : Place ↥L F, (∀ f : ↥(K₁ ⊔ F₀), (f : F) ∈ P.toValuationSubring ↔ f ∈ V₁) → P.IsRational)
      := by
  let E := K₁ ⊔ F₀
  let : Algebra K₁ E := (IntermediateField.inclusion
    (show K₁ ≤ E from le_sup_left)).toRingHom.toAlgebra
  let : Algebra K₁ L := (IntermediateField.inclusion hK₁L).toRingHom.toAlgebra
  have towerE := IsScalarTower.of_algebraMap_eq (R := K₁) (S := E) (A := F) fun _ => rfl
  have tower := IsScalarTower.of_algebraMap_eq (R := K₁) (S := L) (A := F) fun _ => rfl
  have : Algebra.IsAlgebraic K₁ L := by
    constructor
    intro a
    exact ((isIntegral_algHom_iff (IsScalarTower.toAlgHom K₁ L F)
      (algebraMap L F).injective).mp (halg a).isIntegral).isAlgebraic
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap k K₁).injective
  have generate : IntermediateField.adjoin k (Set.range (algebraMap L F)) ⊔ E = ⊤ := by
    have range : Set.range (algebraMap L F) = (L : Set F) := by
      ext x
      exact ⟨fun ⟨a, eq⟩ => eq ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    unfold E
    rw [range, IntermediateField.adjoin_self, ← sup_assoc, sup_eq_left.mpr hK₁L, hgen]
  obtain ⟨forward, reverse⟩ := generate_both (L := L) E generate
  exact unique_rational_prolongation (K := K₁) forward reverse V₁ hK₁V hrat

end Place_existsUnique_forall_mem_iff_adjoin_sup_of_isAlgebraic_of_forall_exists_sub_mem
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place

open _root_.AlgebraicCurves.Places.Proofs in
open Place_existsUnique_forall_mem_iff_adjoin_sup_of_isAlgebraic_of_forall_exists_sub_mem in
open IsLocalRing AlgebraicCurve in
theorem existsUnique_forall_mem_iff_adjoin_sup_of_isAlgebraic_of_forall_exists_sub_mem
    {k₀ : Type u₀} {L : Type uL} {F : Type uF}
    [Field k₀] [Field L] [CharZero L] [Field F] [Algebra k₀ L] [Algebra k₀ F]
      [Algebra L F]
    [IsScalarTower k₀ L F]
    (F₀ : IntermediateField k₀ F) (K₁ : IntermediateField k₀ L)
    (hgen : IntermediateField.adjoin k₀ (Set.range (algebraMap L F)) ⊔ F₀ = ⊤)
    (halg : ∀ x : L, IsAlgebraic ↥K₁ x)
    (V₁ : ValuationSubring ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔ F₀))
    (hK₁V : ∀ (x : ↥K₁) (hx : algebraMap L F (x : L) ∈ IntermediateField.adjoin k₀ (⇑(algebraMap L
      F) '' (↑K₁ : Set L)) ⊔ F₀),
      (⟨algebraMap L F (x : L), hx⟩ : ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ :
        Set L)) ⊔ F₀)) ∈ V₁)
    [IsDiscreteValuationRing ↥V₁]
    (hrat : ∀ v : ↥V₁, ∃ (x : ↥K₁) (hx : algebraMap L F (x : L) ∈ IntermediateField.adjoin k₀
      (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔ F₀),
      v - ⟨⟨algebraMap L F (x : L), hx⟩, hK₁V x hx⟩ ∈ maximalIdeal ↥V₁) :
    (∃! P : Place L F, ∀ f : ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔
      F₀), (f : F) ∈ P.toValuationSubring ↔ f ∈ V₁) ∧
    (∀ P : Place L F, (∀ f : ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔
      F₀), (f : F) ∈ P.toValuationSubring ↔ f ∈ V₁) → P.IsRational) := by
  let E := IntermediateField.adjoin k₀ (algebraMap L F '' (K₁ : Set L)) ⊔ F₀
  have inside (a : K₁) : algebraMap L F (a : L) ∈ E :=
    (show IntermediateField.adjoin k₀ (algebraMap L F '' (K₁ : Set L)) ≤ E from le_sup_left)
      (IntermediateField.subset_adjoin k₀ _ ⟨a, a.property, rfl⟩)
  let : Algebra K₁ F := ((algebraMap L F).comp (algebraMap K₁ L)).toAlgebra
  let : Algebra K₁ E := ((algebraMap K₁ F).codRestrict E inside).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := K₁) (S := L) (A := F) fun _ => rfl
  have towerE := IsScalarTower.of_algebraMap_eq (R := K₁) (S := E) (A := F) fun _ => rfl
  have : Algebra.IsAlgebraic K₁ L := ⟨halg⟩
  have : CharZero K₁ := RingHom.charZero (algebraMap K₁ L)
  have generate : IntermediateField.adjoin k₀ (Set.range (algebraMap L F)) ⊔ E = ⊤ :=
    top_unique (hgen.ge.trans (sup_le_sup le_rfl (show F₀ ≤ E from le_sup_right)))
  obtain ⟨forward, reverse⟩ := generate_both (L := L) E generate
  refine unique_rational_prolongation (K := K₁) forward reverse V₁
    (fun a => hK₁V a (inside a)) ?_
  intro x
  obtain ⟨a, _, zero⟩ := hrat x
  exact ⟨a, zero⟩
end AlgebraicCurve.Place
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
