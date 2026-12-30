/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemFinite
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Localization.FractionRing
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-!
# Valuation Subring exists layer is Discrete Valuation Ring of finite of is Algebraic of
irreducible
-/

@[expose] public section

section ProofImplementation

universe u v

namespace AlgebraicCurves.Valuations.Proofs.DiscreteValuationLayer

open IsLocalRing

namespace BDescL1

theorem mem_of_isIntegral {L : Type u} [Field L] (A : ValuationSubring L) {x : L}
    (hx : IsIntegral ↥A x) : x ∈ A :=
  (A.valuation_le_one_iff x).mp
    ((ValuationRing.integers (↥A) L).isIntegral_iff_v_le_one.mp hx)

theorem mem_maximalIdeal_iff_inv_not_mem {L : Type u} [Field L] (A : ValuationSubring L) (x : L) (hx
  : x ∈ A) (hx0 : x ≠ 0) :
    (⟨x, hx⟩ : ↥A) ∈ maximalIdeal ↥A ↔ x⁻¹ ∉ A :=
  (A.coe_mem_nonunits_iff (a := ⟨x, hx⟩)).symm.trans
    (A.mem_nonunits_iff_or.trans (or_iff_right hx0))

theorem residue_eq_zero_iff_inv_not_mem {L : Type u} [Field L] (A : ValuationSubring L) (x : L)
    (hx : x ∈ A) (hx0 : x ≠ 0) :
    IsLocalRing.residue ↥A ⟨x, hx⟩ = 0 ↔ x⁻¹ ∉ A := by
  apply not_iff_not.mp
  rw [not_not]
  change IsLocalRing.residue ↥A ⟨x, hx⟩ ≠ 0 ↔ _
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  exact Submonoid.isUnit_iff_of_ne_zero (S := A.toSubring) (a := ⟨x, hx⟩) hx0

theorem isUnit_of_inv_mem {L : Type u} [Field L] (B : Subring L) (x : L)
    (hx : x ∈ B) (hxi : x⁻¹ ∈ B) (hx0 : x ≠ 0) :
    IsUnit (⟨x, hx⟩ : ↥B) :=
  (Submonoid.isUnit_iff_of_ne_zero (S := B) (a := ⟨x, hx⟩) hx0).mpr hxi

theorem inv_mem_of_isUnit {L : Type u} [Field L] (B : Subring L) (x : ↥B) (hx : IsUnit x) : ((x :
  L))⁻¹ ∈ B :=
  Submonoid.inv_mem_of_isUnit (S := B) (a := x) hx

end BDescL1

namespace GenLoc

theorem exists_frac_unit_of_mem_valuationSubring
    {B : Type u} [CommRing B] [IsDedekindDomain B]
    {E : Type v} [Field E] [Algebra B E] [IsFractionRing B E]
    (V : ValuationSubring E) (hBV : ∀ b : B, algebraMap B E b ∈ V) (hV : V ≠ ⊤)
    (c : E) (hc : c ∈ V) :
    ∃ b s : B, s ≠ 0 ∧ algebraMap B E s ∉ V.nonunits ∧ c * algebraMap B E s = algebraMap B E b := by
  obtain ⟨v, hv, hmem⟩ := V.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem hBV hV
  have hc' : c ∈ v.valuationSubringAtPrime E := hv ▸ hc
  obtain ⟨b, s, hs, hcs⟩ := (v.mem_valuationSubringAtPrime_iff c).mp hc'
  exact ⟨b, s, fun hs0 ↦ hs (hs0 ▸ v.asIdeal.zero_mem), fun hsu ↦ hs ((hmem s).mpr hsu), hcs⟩

end GenLoc
end AlgebraicCurves.Valuations.Proofs.DiscreteValuationLayer

namespace ValuationSubring

open _root_.AlgebraicCurves.Valuations.Proofs.DiscreteValuationLayer
open _root_.IsLocalRing


/-- A finite set in an algebraic valuation ring lies in a finite DVR layer.
The layer is the localization of its finite normalization at the center of the valuation. -/
theorem exists_layer_isDiscreteValuationRing_of_finite_of_isAlgebraic_of_irreducible
    {L : Type u} [Field L] [CharZero L] (A : ValuationSubring L)
    (C' : Subring L) (hC'A : ∀ c : L, c ∈ C' → c ∈ A) [IsDiscreteValuationRing ↥C'] (ϖ' : ↥C')
      (hϖ'irr : Irreducible ϖ')
    (hϖ' : ∀ d : ↥C', IsLocalRing.residue ↥A ⟨(d : L), hC'A d d.property⟩ = 0 ↔
      ∃ d' : ↥C', d = ϖ' * d')
    (halg : ∀ a : L, a ∈ A → IsAlgebraic ↥C' a)
    (S : Finset L) (hS : ∀ s ∈ S, s ∈ A) :
    ∃ (C'' : Subring L) (_ : IsDomain ↥C'') (_ : IsDiscreteValuationRing ↥C'') (ϖ'' : ↥C'') (e : ℕ)
      (R : Subring L)
      (_ : C' ≤ C'') (hC'R : C' ≤ R) (hC''A : ∀ c : L, c ∈ C'' → c ∈ A),
      (∀ s ∈ S, s ∈ C'') ∧
      (∀ c : L, c ∈ C'' ↔ c ∈ A ∧ c ∈ Subfield.closure ((C' : Set L) ∪ ↑S)) ∧
      Irreducible ϖ'' ∧
      (∀ d : ↥C'', IsLocalRing.residue ↥A ⟨(d : L), hC''A d d.property⟩ = 0 ↔
        ∃ d' : ↥C'', d = ϖ'' * d') ∧
      1 ≤ e ∧ (∃ v : L, v ∈ C'' ∧ v⁻¹ ∈ C'' ∧ ((ϖ' : ↥C') : L) = v * ((ϖ'' : ↥C'') : L) ^ e) ∧
      R ≤ C'' ∧ (letI : Algebra ↥C' ↥R := (Subring.inclusion hC'R).toAlgebra; Module.Finite ↥C' ↥R)
        ∧
      (∀ c : L, c ∈ C'' → ∃ r s : L, r ∈ R ∧ s ∈ R ∧ s ≠ 0 ∧ s⁻¹ ∈ C'' ∧ c * s = r) := by
  let C := ↥C'
  have : FaithfulSMul C L :=
    (faithfulSMul_iff_algebraMap_injective C L).2 Subtype.val_injective
  let K := FractionRing C
  let : Algebra K L := FractionRing.liftAlgebra C L
  have : IsScalarTower C K L := FractionRing.isScalarTower_liftAlgebra C L
  have hK : (algebraMap K L).fieldRange = Subfield.closure (C' : Set L) := by
    refine le_antisymm ?_ (Subfield.closure_le.mpr ?_)
    · rintro x ⟨k, rfl⟩
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective C k
      rw [← h, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact div_mem (Subfield.subset_closure a.property) (Subfield.subset_closure b.property)
    · intro x hx
      exact ⟨algebraMap C K ⟨x, hx⟩, (IsScalarTower.algebraMap_apply C K L ⟨x, hx⟩).symm⟩
  let E := IntermediateField.adjoin K (↑S : Set L)
  have hE : E.toSubfield = Subfield.closure ((C' : Set L) ∪ ↑S) := by
    rw [IntermediateField.adjoin_toSubfield]
    change Subfield.closure (((algebraMap K L).fieldRange : Set L) ∪ ↑S) = _
    rw [Subfield.closure_union, Subfield.closure_union, Subfield.closure_eq, hK]
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun s hs ↦
      ((halg s (hS s hs)).extendScalars (IsFractionRing.injective C K)).isIntegral
  have : IsScalarTower C E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let i := algebraMap E L
  let O := A.comap i
  have hϖA : (ϖ' : L) ∈ A.nonunits :=
    A.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp
      ((hϖ' ϖ').mpr ⟨1, (mul_one _).symm⟩))
  have hOne : O ≠ ⊤ := by
    intro htop
    have h : ((algebraMap C E ϖ')⁻¹ : E) ∈ O := htop.symm ▸ ValuationSubring.mem_top _
    have hi : (ϖ' : L)⁻¹ ∈ A := h
    have hϖ0 : (ϖ' : L) ≠ 0 := fun hzero ↦ hϖ'irr.ne_zero (Subtype.ext hzero)
    exact (A.mem_nonunits_iff_or.mp hϖA).resolve_left hϖ0 hi
  have : IsDiscreteValuationRing O :=
    ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
      (A := C) (K := K) (L := E) O (fun c ↦ hC'A c c.property) hOne
  let C'' : Subring L := A.toSubring ⊓ E.toSubfield.toSubring
  let j : O →+* C'' := (i.comp O.subtype).codRestrict C'' fun x ↦ ⟨x.property, x.val.property⟩
  let e₀ : O ≃+* C'' := RingEquiv.ofBijective j
    ⟨fun x y h ↦ Subtype.ext (i.injective (congrArg ((↑) : C'' → L) h)), fun x ↦
      ⟨⟨⟨x, x.property.2⟩, x.property.1⟩, Subtype.ext rfl⟩⟩
  have : IsDiscreteValuationRing C'' :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e₀
  have hC''A (x : L) (hx : x ∈ C'') : x ∈ A := hx.1
  have hCC : C' ≤ C'' := fun x hx ↦
    ⟨hC'A x hx, hE.symm ▸ Subfield.subset_closure (Or.inl hx)⟩
  have hSC (x : L) (hx : x ∈ S) : x ∈ C'' :=
    ⟨hS x hx, IntermediateField.subset_adjoin K (↑S : Set L) hx⟩
  have hres (x : C'') : IsLocalRing.residue A ⟨(x : L), hC''A x x.property⟩ = 0 ↔
      x ∈ IsLocalRing.maximalIdeal C'' := by
    obtain ⟨y, rfl⟩ := e₀.surjective x
    rw [IsLocalRing.residue_eq_zero_iff, ← A.coe_mem_nonunits_iff]
    change i (y : E) ∈ A.nonunits ↔ _
    have hnon : i (y : E) ∈ A.nonunits ↔ (y : E) ∈ O.nonunits := by
      rw [A.mem_nonunits_iff_or, O.mem_nonunits_iff_or, ← map_inv₀ i,
        map_eq_zero_iff i i.injective]
      rfl
    rw [hnon, O.coe_mem_nonunits_iff,
      IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      _root_.mem_nonunits_iff, _root_.mem_nonunits_iff, MulEquiv.isUnit_map e₀]
  let : Algebra C C'' := (Subring.inclusion hCC).toAlgebra
  have : FaithfulSMul C C'' := (faithfulSMul_iff_algebraMap_injective C C'').2
    (fun a b h ↦ Subtype.ext (congrArg ((↑) : C'' → L) h))
  have : IsLocalHom (algebraMap C C'') := by
    refine ((IsLocalRing.local_hom_tfae (algebraMap C C'')).out 4 1).mp fun c hc ↦ ?_
    change algebraMap C C'' c ∈ IsLocalRing.maximalIdeal C''
    apply (hres _).mp
    apply (hϖ' c).mpr
    rwa [hϖ'irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible C''
  let e := Stacks.DiscreteValuationRing.Ramification.ramificationIdx C C''
  have he : 1 ≤ e := Stacks.DiscreteValuationRing.Ramification.one_le_ramificationIdx C C''
  open Stacks.DiscreteValuationRing.Ramification in
  have hval : IsDiscreteValuationRing.addVal C'' (π ^ e) =
      IsDiscreteValuationRing.addVal C'' (algebraMap C C'' ϖ') := by
    rw [hπ.addVal_pow, addVal_algebraMap_eq_ramificationIdx C C'' ϖ' hϖ'irr]
  obtain ⟨u, hu⟩ := (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mp hval
  let B := integralClosure C E
  have : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension K E
  have : IsDedekindDomain B := integralClosure.isDedekindDomain C K E
  have : Module.Finite C B := IsIntegralClosure.finite C K E B
  let R := B.toSubring.map i
  let image : B ≃+* R := B.toSubring.equivMapOfInjective i i.injective
  have hCR : C' ≤ R := fun x hx ↦ (image (algebraMap C B ⟨x, hx⟩)).property
  have hBA (b : B) : i (b : E) ∈ A := by
    let : Algebra C A := (C'.subtype.codRestrict A fun c ↦ hC'A c c.property).toAlgebra
    have : IsScalarTower C A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact BDescL1.mem_of_isIntegral A (b.property.algebraMap (B := L)).tower_top
  have hRC : R ≤ C'' := by
    intro x hx
    obtain ⟨b, hb⟩ := image.surjective ⟨x, hx⟩
    have hbx : i (b : E) = x := congrArg ((↑) : R → L) hb
    rw [← hbx]
    exact ⟨hBA b, b.val.property⟩
  have hfinite : (letI : Algebra C R := (Subring.inclusion hCR).toAlgebra; Module.Finite C R) := by
    let : Algebra C R := (Subring.inclusion hCR).toAlgebra
    let g : B →ₐ[C] R := { image.toRingHom with commutes' := fun _ ↦ rfl }
    exact Module.Finite.of_surjective g.toLinearMap image.surjective
  refine ⟨C'', inferInstance, inferInstance, π, e, R, hCC, hCR, hC''A, hSC, ?_, hπ, ?_,
    he, ?_, hRC, hfinite, ?_⟩
  · intro x
    change x ∈ A ∧ x ∈ E.toSubfield ↔ _
    rw [hE]
  · intro x
    rw [hres, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    rfl
  · refine ⟨((u : C'') : L), (u : C'').property,
      Submonoid.inv_mem_of_isUnit (S := C'') (a := (u : C'')) u.isUnit, ?_⟩
    rw [mul_comm]
    exact congrArg Subtype.val hu.symm
  · intro x hx
    obtain ⟨b, s, hs, hsn, h⟩ :=
      GenLoc.exists_frac_unit_of_mem_valuationSubring (B := B) O hBA hOne (⟨x, hx.2⟩ : E) hx.1
    refine ⟨image b, image s, (image b).property, (image s).property, ?_, ?_, ?_⟩
    · exact (i.injective.ne ((IsFractionRing.injective B E).ne hs))
    · change (i (s : E))⁻¹ ∈ A ∧ (i (s : E))⁻¹ ∈ E
      refine ⟨?_, E.inv_mem (s : E).property⟩
      exact not_not.mp (fun hInv ↦ hsn (O.mem_nonunits_iff_or.mpr (Or.inr hInv)))
    · exact congrArg i h

end ValuationSubring
end ProofImplementation
