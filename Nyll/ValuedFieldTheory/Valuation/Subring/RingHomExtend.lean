/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Order.Zorn
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.IntegralCriterion

/-!
# Extending a specialization to a valuation

Localize at the kernel and take a minimal dominating valuation subring.
Its residue field is algebraic over the original residue field: any
valuation on the residue field trivial on that base could otherwise
refine the chosen valuation. Embed the algebraic extension in the
algebraically closed target.
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

variable {L : Type*} [Field L]

/-- Pull back a valuation on the residue field. -/
private theorem refine_residue (V : ValuationSubring L) (W : ValuationSubring (ResidueField V)) :
    ∃ U : ValuationSubring L, U ≤ V ∧ ∀ a : V, (a : L) ∈ U ↔ residue V a ∈ W := by
  let B := (W.toSubring.comap (residue V)).map V.subtype
  have mem (a : V) : (a : L) ∈ B ↔ residue V a ∈ W := by
    refine ⟨?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    rintro ⟨b, hb, h⟩
    have he : b = a := Subtype.ext h
    exact he ▸ (show residue V b ∈ W from hb)
  have small (x : L) (hx : x ∈ V.nonunits) : x ∈ B :=
    (mem ⟨x, V.nonunits_subset hx⟩).mpr (by
      rw [(residue_eq_zero_iff _).mpr ((V.coe_mem_nonunits_iff (a := ⟨x,
        V.nonunits_subset hx⟩)).mp hx)]
      exact W.zero_mem)
  have total (x : L) : x ∈ B ∨ x⁻¹ ∈ B := by
    by_cases hx : x ∈ V
    · let a : V := ⟨x, hx⟩
      rcases W.mem_or_inv_mem (residue V a) with ha | ha
      · exact Or.inl ((mem a).mpr ha)
      by_cases hu : IsUnit a
      · obtain ⟨u, hu⟩ := hu
        have hh : residue V (↑(u⁻¹) : V) ∈ W := by
          rw [← hu] at ha
          rwa [map_units_inv]
        right
        have h := (mem (↑(u⁻¹) : V)).mpr hh
        change V.subtype (↑(u⁻¹) : V) ∈ B at h
        rw [map_units_inv, hu] at h
        exact h
      · exact Or.inl (small x ((V.coe_mem_nonunits_iff (a := a)).mpr ((mem_maximalIdeal a).mpr hu)))
    · exact Or.inr (small _ (V.inv_mem_nonunits_iff.mpr (Or.inr hx)))
  refine ⟨.ofSubring B total, ?_, mem⟩
  rintro x ⟨a, _, rfl⟩
  exact a.property

section

variable {R : Type*} [CommRing R] [IsLocalRing R] (f : R →+* L)

private def dominates (V : ValuationSubring L) : Prop :=
  (∀ a, f a ∈ V) ∧ ∀ a ∈ maximalIdeal R, f a ∈ V.nonunits

private theorem minimal_over : ∃ V, Minimal (dominates f) V := by
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  have initial : dominates f V := by
    refine ⟨hV, fun a ha ↦ (V.coe_mem_nonunits_iff (a := ⟨f a, hV a⟩)).mpr ?_⟩
    apply (mem_maximalIdeal _).mpr
    exact fun hu ↦ (mem_maximalIdeal a).mp ha (IsUnit.of_map (f.codRestrict V.toSubring hV) a hu)
  suffices ∃ U, U ≤ V ∧ Minimal (dominates f) U by
    obtain ⟨U, _, hU⟩ := this
    exact ⟨U, hU⟩
  refine zorn_ge_nonempty₀ {V | dominates f V} (fun c hc chain Y hY ↦ ?_) V initial
  · let B := ⨅ Z : c, Z.val.toSubring
    have total (x : L) : x ∈ B ∨ x⁻¹ ∈ B := by
      by_cases hx : x ∈ B
      · exact Or.inl hx
      right
      unfold B at hx ⊢
      rw [Subring.mem_iInf] at hx ⊢
      obtain ⟨Z, hZ⟩ := not_forall.mp hx
      have hz := (Z.val.mem_or_inv_mem x).resolve_left hZ
      intro T
      by_cases he : Z.val = T.val
      · exact he ▸ hz
      have comp : T.val ≤ Z.val ∨ Z.val ≤ T.val := by
        rcases chain Z.property T.property he with ht | ht
        · exact Or.inl ht
        · exact Or.inr ht
      rcases comp with ht | ht
      · exact (T.val.mem_or_inv_mem x).resolve_left fun h ↦ hZ (ht h)
      · exact ht hz
    let U := ValuationSubring.ofSubring B total
    have below (Z) (hZ : Z ∈ c) : U ≤ Z :=
      iInf_le (fun T : c ↦ T.val.toSubring) ⟨Z, hZ⟩
    refine ⟨U, ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩, below⟩
    · change f a ∈ B
      exact Subring.mem_iInf.mpr fun Z ↦ (hc Z.property).1 a
    · exact nonunits_le_nonunits.mpr (below Y hY) ((hc hY).2 a ha)

private theorem minimal_residue_integral (V : ValuationSubring L)
    (h : Minimal (dominates f) V) (j : R →+* V) [IsLocalHom j]
    (hj : V.subtype.comp j = f) :
    let : Algebra (ResidueField R) (ResidueField V) := (ResidueField.map j).toAlgebra
    Algebra.IsIntegral (ResidueField R) (ResidueField V) := by
  intro alg
  let g := algebraMap (ResidueField R) (ResidueField V)
  let : Algebra (ResidueField R) g.range := g.rangeRestrict.toAlgebra
  have : IsScalarTower (ResidueField R) g.range (ResidueField V) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (ResidueField R) g.range :=
    ⟨g.rangeRestrict.isIntegral_of_surjective g.rangeRestrict_surjective⟩
  refine ⟨fun x ↦ isIntegral_trans x (show IsIntegral g.range x from ?_)⟩
  apply g.range.isIntegral_of_mem_all_valuationSubrings
  intro W hw
  obtain ⟨U, hu, mem⟩ := refine_residue V W
  have du : dominates f U := by
    refine ⟨fun a ↦ ?_, fun a ha ↦ nonunits_le_nonunits.mpr hu (h.prop.2 a ha)⟩
    rw [← hj, RingHom.comp_apply]
    exact (mem (j a)).mpr (hw ⟨residue R a, ResidueField.map_residue j a⟩)
  obtain ⟨a, rfl⟩ := residue_surjective x
  have back : V ≤ U := h.2 du hu
  exact (mem a).mp (back a.property)

end

theorem exists_ringHom_extend_of_isAlgClosed
    {L Ω : Type*} [Field L] [Field Ω] [IsAlgClosed Ω] (R : Subring L) (φ : R →+* Ω) :
    ∃ (O : ValuationSubring L) (h : R ≤ O.toSubring) (ψ : O →+* Ω),
      ψ.comp (Subring.inclusion h) = φ ∧ RingHom.ker ψ = IsLocalRing.maximalIdeal O := by
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let B := Localization.AtPrime P
  have hf (s : P.primeCompl) : IsUnit (R.subtype s) := by
    apply isUnit_iff_ne_zero.mpr
    exact fun h ↦ s.property (show (s : R) ∈ P from
      (Subtype.ext h : (s : R) = 0).symm ▸ P.zero_mem)
  have hg (s : P.primeCompl) : IsUnit (φ s) :=
    isUnit_iff_ne_zero.mpr fun h ↦ s.property (RingHom.mem_ker.mpr h)
  let f : B →+* L := IsLocalization.lift hf
  let g : B →+* Ω := IsLocalization.lift hg
  have : IsLocalHom g := by
    refine ⟨fun b hb ↦ ?_⟩
    obtain ⟨⟨a, t⟩, he⟩ := IsLocalization.surj P.primeCompl b
    change b * algebraMap R B t = algebraMap R B a at he
    have ha : IsUnit (φ a) := by
      have h := (hb.mul ((IsLocalization.map_units B t).map g))
      rw [← map_mul, he,
        show g (algebraMap R B a) = φ a from IsLocalization.lift_eq (S := B) hg a] at h
      exact h
    have hu : a ∈ P.primeCompl := fun h ↦ ha.ne_zero (RingHom.mem_ker.mp h)
    apply isUnit_of_mul_isUnit_left (y := algebraMap R B t)
    rw [he]
    exact IsLocalization.map_units B (⟨a, hu⟩ : P.primeCompl)
  obtain ⟨V, hV⟩ := minimal_over f
  let j : B →+* V := f.codRestrict V hV.prop.1
  have : IsLocalHom j := by
    refine ⟨fun b hb ↦ notMem_maximalIdeal.mp fun h ↦ ?_⟩
    exact (mem_maximalIdeal (j b)).mp ((V.coe_mem_nonunits_iff (a := j b)).mp (hV.prop.2 b h)) hb
  let : Algebra (ResidueField B) (ResidueField V) := (ResidueField.map j).toAlgebra
  let : Algebra (ResidueField B) Ω := (ResidueField.lift g).toAlgebra
  have : Algebra.IsIntegral (ResidueField B) (ResidueField V) :=
    minimal_residue_integral f V hV j rfl
  let e : ResidueField V →ₐ[ResidueField B] Ω := IsAlgClosed.lift
  have hr (r : R) : (j (algebraMap R B r) : L) = (r : L) := IsLocalization.lift_eq (S := B) hf r
  have hle : R ≤ V.toSubring := fun x hx ↦
    (show (j (algebraMap R B ⟨x, hx⟩) : L) = x from hr ⟨x, hx⟩) ▸
      (j (algebraMap R B ⟨x, hx⟩)).property
  refine ⟨V, hle, e.toRingHom.comp (residue V), ?_, ?_⟩
  · apply RingHom.ext
    intro a
    have h : (Subring.inclusion hle a : V) = j (algebraMap R B a) := Subtype.ext (hr a).symm
    change e (residue V (Subring.inclusion hle a)) = φ a
    rw [h, ← ResidueField.map_residue j]
    exact (e.commutes (residue B (algebraMap R B a))).trans
      ((ResidueField.lift_residue_apply g _).trans (IsLocalization.lift_eq (S := B) hg a))
  · ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ e.injective,
      residue_eq_zero_iff]

end ValuationSubring
