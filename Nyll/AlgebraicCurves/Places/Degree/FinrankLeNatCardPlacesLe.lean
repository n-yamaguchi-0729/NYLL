/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.FunctionFields.Constants.FinrankAlongEqTraceEqConstantExtensionAlgClosed

/-!
# Constant extensions and a simple coordinate

Independence over the coordinate field follows by base change of the
coordinate square. A place in the support of a pulled-back function
restricts to a proper valuation ring, so the unique extension of places
covers both the zeros and the poles.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Finrank_le_and_natCard_places_le_of_constantFieldExtension_adjoin

open scoped IntermediateField

noncomputable section

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace ConstantFieldAdjoin
open _root_.AlgebraicCurve

section Main

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
variable {F : Type*} [Field F] [Algebra k F]
variable {K' : Type*} [Field K'] [Algebra k K']
variable {L : Type*} [Field L] [Algebra K' L] (t : L) (E : IntermediateField K'⟮t⟯ L)
variable [Algebra F E] [Algebra k E] [IsScalarTower k K' E] [IsScalarTower k F E]

theorem exists_mul_aeval_eq (l : K'⟮t⟯) :
    ∃ p q : Polynomial K', Polynomial.aeval t q ≠ 0 ∧ (l : L) * Polynomial.aeval t q =
      Polynomial.aeval t p := by
  by_cases zero : (l : L) = 0
  · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero, zero_mul, map_zero]⟩
  obtain ⟨p, q, eq⟩ := (IntermediateField.mem_adjoin_simple_iff K' (l : L)).mp l.property
  have good : Polynomial.aeval t q ≠ 0 := fun bad => zero (eq.trans (by rw [bad, div_zero]))
  exact ⟨p, q, good, (eq_div_iff good).mp eq⟩

open IntermediateField in
private theorem simple_field {C D : Type*} [Field C] [Field D] [Algebra C D]
    {x : D} (hx : Transcendental C x) :
    ∃ z : C⟮x⟯, Transcendental C z ∧ FiniteDimensional C⟮z⟯ C⟮x⟯ := by
  let z := AdjoinSimple.gen C x
  have full : C⟮z⟯ = ⊤ := by
    apply IntermediateField.lift_injective
    rw [lift_adjoin_simple, lift_top]
    rfl
  refine ⟨z, fun h => hx (h.algHom C⟮x⟯.val), ?_⟩
  rw [full]
  exact FiniteDimensional.of_finrank_pos (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)

open IntermediateField in
open AlgebraicCurves.FunctionFields.Proofs in
open FinrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed.TRGBody in
omit [CharZero k] in
theorem finrank_le_finrank (y : F) (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ F]
    (hyt : (algebraMap F E y : L) = t)
    (hfg' : ∃ x : E, Transcendental K' x ∧ FiniteDimensional K'⟮x⟯ E)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F E)) = ⊤)
    [FiniteDimensional K'⟮t⟯ E] :
    Module.finrank k⟮y⟯ F ≤ Module.finrank K'⟮t⟯ E := by
  classical
  let : Algebra k L := ((algebraMap K' L).comp (algebraMap k K')).toAlgebra
  have : IsScalarTower k K' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra k K'⟮t⟯ := ((algebraMap K' K'⟮t⟯).comp (algebraMap k K')).toAlgebra
  have : IsScalarTower k K' K'⟮t⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := ((E.val.restrictScalars K').restrictScalars k).comp (IsScalarTower.toAlgHom k F E)
  have inside : k⟮y⟯ ≤ (K'⟮t⟯.restrictScalars k).comap f := by
    apply adjoin_simple_le_iff.mpr
    change (algebraMap F E y : L) ∈ K'⟮t⟯
    rw [hyt]
    exact mem_adjoin_simple_self _ _
  let j : k⟮y⟯ →ₐ[k] K'⟮t⟯ :=
    (f.comp k⟮y⟯.val).codRestrict (K'⟮t⟯.restrictScalars k).toSubalgebra
      fun z => inside z.property
  let : Algebra k⟮y⟯ K'⟮t⟯ := j.toRingHom.toAlgebra
  have : IsScalarTower k k⟮y⟯ K'⟮t⟯ := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have gen : adjoin K' (Set.range (algebraMap k⟮y⟯ K'⟮t⟯)) = ⊤ := by
    apply top_unique
    have all : K'⟮j (AdjoinSimple.gen k y)⟯ = ⊤ := by
      apply IntermediateField.lift_injective
      rw [lift_adjoin_simple, lift_top]
      exact congrArg (fun z : L => K'⟮z⟯) hyt
    rw [← all]
    exact adjoin_simple_le_iff.mpr (subset_adjoin _ _ ⟨AdjoinSimple.gen k y, rfl⟩)
  have tr : Transcendental K' t := by
    obtain ⟨z, hz, _⟩ := hfg'
    have h := transcendental_algebraMap_of_adjoin_range_eq_top
      (x := y) (K := k) (inferInstance : FiniteDimensional k⟮y⟯ F) ⟨z, hz⟩ hgen
    rw [← hyt]
    have : IsScalarTower K' E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (transcendental_algebraMap_iff (R := K') (A := L) (algebraMap E L).injective).mpr h
  let b := Module.finBasis k⟮y⟯ F
  have independent : LinearIndependent K'⟮t⟯ (fun i => algebraMap F E (b i)) :=
    linearIndependent_algebraMap k k⟮y⟯ (simple_field hy) F ⟨y, hy, inferInstance⟩
      k⟮y⟯.val K' K'⟮t⟯ (simple_field tr) gen E hfg' hgen (IsScalarTower.toAlgHom K' K'⟮t⟯ E)
      (fun _ => rfl) b b.linearIndependent
  simpa only [Fintype.card_fin] using independent.fintype_card_le_finrank

omit [CharZero k] in
theorem natCard_places_le (y : F) (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ F]
    [AlgebraicCurve.IsCurveOver k F]
    (hfg' : ∃ x : E, Transcendental K' x ∧ FiniteDimensional K'⟮x⟯ E)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F E)) = ⊤)
    (u : F) (_hu : u ≠ 0) :
    (Finite {P : AlgebraicCurve.Place K' E // 0 < P.ord (algebraMap F E u)} ∧
      Nat.card {P : AlgebraicCurve.Place K' E // 0 < P.ord (algebraMap F E u)} ≤
        Nat.card {P : AlgebraicCurve.Place k F // 0 < P.ord u}) ∧
      (Finite {P : AlgebraicCurve.Place K' E // P.ord (algebraMap F E u) < 0} ∧
      Nat.card {P : AlgebraicCurve.Place K' E // P.ord (algebraMap F E u) < 0} ≤
        Nat.card {P : AlgebraicCurve.Place k F // P.ord u < 0}) := by
  classical
  choose lift above order unique using
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      k F K' E ⟨y, hy, inferInstance⟩ hfg' hgen
  have cover (P : Place K' E) (nz : P.ord (algebraMap F E u) ≠ 0) : ∃ v, lift v = P := by
    let A := P.toValuationSubring.comap (algebraMap F E)
    have constants (c : k) : algebraMap k F c ∈ A := by
      change algebraMap F E (algebraMap k F c) ∈ P.toValuationSubring
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k K' E]
      exact P.algebraMap_mem' _
    have proper : A ≠ ⊤ := by
      intro eq
      have regular (x : F) : algebraMap F E x ∈ P.toValuationSubring := by
        change x ∈ A
        rw [eq]
        exact ValuationSubring.mem_top _
      exact nz (P.ord_eq_zero_of_mem_of_inv_mem (regular u)
        (by rw [← map_inv₀]; exact regular u⁻¹))
    obtain ⟨v, hv, _⟩ := (Place.uniquePlace_iff_proper y A constants).mpr proper
    exact ⟨v, (unique v P hv.symm).symm⟩
  have compare (test : ℤ → Prop) (nonzero : ∀ a, test a → a ≠ 0) :
      Finite {P : Place K' E // test (P.ord (algebraMap F E u))} ∧
      Nat.card {P : Place K' E // test (P.ord (algebraMap F E u))} ≤
        Nat.card {v : Place k F // test (v.ord u)} := by
    have finite : {v : Place k F | test (v.ord u)}.Finite :=
      (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := k) u).subset
        (fun _ h => nonzero _ h)
    have : Finite {v : Place k F // test (v.ord u)} := finite.to_subtype
    let push : {v : Place k F // test (v.ord u)} →
        {P : Place K' E // test (P.ord (algebraMap F E u))} :=
      fun v => ⟨lift v.val, by rw [order]; exact v.property⟩
    have onto : Function.Surjective push := by
      rintro ⟨P, hP⟩
      obtain ⟨v, rfl⟩ := cover P (nonzero _ hP)
      rw [order] at hP
      exact ⟨⟨v, hP⟩, rfl⟩
    exact ⟨Finite.of_surjective push onto, Nat.card_le_card_of_surjective push onto⟩
  exact ⟨compare (0 < ·) (fun _ h => h.ne'), compare (· < 0) (fun _ h => h.ne)⟩

omit [IsAlgClosed k] [CharZero k] in
theorem finiteDimensional_adjoin_of_coe_eq [FiniteDimensional K'⟮t⟯ E] (x : E) (hx : (x : L) = t) :
    FiniteDimensional K'⟮x⟯ E := by
  let f := E.val.restrictScalars K'
  have image : K'⟮x⟯.map f = K'⟮t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact congrArg (fun z : L => K'⟮z⟯) hx
  have mem (z : K'⟮t⟯) : algebraMap K'⟮t⟯ E z ∈ K'⟮x⟯ := by
    have hz : (z : L) ∈ K'⟮x⟯.map f := by rw [image]; exact z.property
    obtain ⟨a, ha, eq⟩ := (IntermediateField.mem_map _).mp hz
    exact (show a = algebraMap K'⟮t⟯ E z from Subtype.ext eq) ▸ ha
  let : Algebra K'⟮t⟯ K'⟮x⟯ := ((algebraMap K'⟮t⟯ E).codRestrict K'⟮x⟯ mem).toAlgebra
  have : IsScalarTower K'⟮t⟯ K'⟮x⟯ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite K'⟮t⟯ K'⟮x⟯ E

theorem adjoin_adjoin_subset {K' : Type*} [Field K'] {L : Type*} [Field L] [Algebra K' L] (S : Set
  L) (t : L)
    (ht : t ∈ IntermediateField.adjoin K' S) :
    ((IntermediateField.adjoin K'⟮t⟯ S : IntermediateField K'⟮t⟯ L) : Set L) ⊆
      ((IntermediateField.adjoin K' S : IntermediateField K' L) : Set L) := by
  change IntermediateField.restrictScalars K' (IntermediateField.adjoin K'⟮t⟯ S) ≤
    IntermediateField.adjoin K' S
  rw [IntermediateField.restrictScalars_adjoin_eq_sup]
  exact sup_le (IntermediateField.adjoin_simple_le_iff.mpr ht) le_rfl

omit [IsAlgClosed k] [CharZero k] in
theorem adjoin_range_eq_top
    (hEle : (E : Set L) ⊆
      ((IntermediateField.adjoin K' (Set.range fun u : F => (algebraMap F E u : L)) :
        IntermediateField K' L) : Set L)) :
    IntermediateField.adjoin K' (Set.range (algebraMap F E)) = ⊤ := by
  let f := E.val.restrictScalars K'
  apply IntermediateField.map_injective f
  apply le_antisymm (IntermediateField.map_mono f le_top)
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rintro _ ⟨a, _, rfl⟩
  exact hEle a.property

end Main

end AlgebraicCurve.ConstantFieldAdjoin

end

open scoped IntermediateField in
theorem _root_.AlgebraicCurve.finrank_le_and_natCard_places_le_of_constantFieldExtension_adjoin
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {F : Type*} [Field F] [Algebra k F] [AlgebraicCurve.IsCurveOver k F]
    (y : F) (hy : Transcendental k y)
    [FiniteDimensional (IntermediateField.adjoin k ({y} : Set F)) F]
    {K' : Type*} [Field K'] [Algebra k K']
    {L : Type*} [Field L] [Algebra K' L] (t : L) (ht : Transcendental K' t)
    (E : IntermediateField (IntermediateField.adjoin K' ({t} : Set L)) L)
    [FiniteDimensional (IntermediateField.adjoin K' ({t} : Set L)) E]
    [Algebra F E] [Algebra k E] [IsScalarTower k K' E] [IsScalarTower k F E]
    (hyt : (algebraMap F E y : L) = t)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F E)) = ⊤) :
    Module.finrank (IntermediateField.adjoin k ({y} : Set F)) F ≤
        Module.finrank (IntermediateField.adjoin K' ({t} : Set L)) E ∧
      ∀ u : F, u ≠ 0 →
        (Finite {P : AlgebraicCurve.Place K' E // 0 < P.ord (algebraMap F E u)} ∧
          Nat.card {P : AlgebraicCurve.Place K' E // 0 < P.ord (algebraMap F E u)} ≤
            Nat.card {P : AlgebraicCurve.Place k F // 0 < P.ord u}) ∧
        (Finite {P : AlgebraicCurve.Place K' E // P.ord (algebraMap F E u) < 0} ∧
          Nat.card {P : AlgebraicCurve.Place K' E // P.ord (algebraMap F E u) < 0} ≤
            Nat.card {P : AlgebraicCurve.Place k F // P.ord u < 0}) := by
  have tr : Transcendental K' (algebraMap F E y) := by
    intro alg
    apply ht
    rw [← hyt]
    exact alg.algHom (E.val.restrictScalars K')
  have data : ∃ x : E, Transcendental K' x ∧ FiniteDimensional K'⟮x⟯ E :=
    ⟨_, tr, AlgebraicCurve.ConstantFieldAdjoin.finiteDimensional_adjoin_of_coe_eq t E _ hyt⟩
  refine ⟨AlgebraicCurve.ConstantFieldAdjoin.finrank_le_finrank t E y hy hyt data hgen, ?_⟩
  exact AlgebraicCurve.ConstantFieldAdjoin.natCard_places_le t E y hy data hgen
end AlgebraicCurves.Places.Proofs.Finrank_le_and_natCard_places_le_of_constantFieldExtension_adjoin
end ProofImplementation
