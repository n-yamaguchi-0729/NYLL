/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.LaurentBaseChange
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.Localization.Basic

/-! # Laurent series presentations and the maximal ideal of a valuation ring -/

@[expose] public section

namespace ValuationSubring

open ModularCurve IsLocalRing

/-- A change of a Laurent series presentation that fixes residual coefficients fixes the
residue class in the valuation ring. -/
theorem mem_and_sub_mem_maximalIdeal_of_gaussPresentation_of_coe_eq_of_coeffMap_residue_comp_eq
    {L : Type} [Field L] (A : ValuationSubring L)
    (F : IntermediateField L (LaurentSeries L))
    (O : ValuationSubring F)
    (hO : ∀ f : F, f ∈ O ↔
      ∃ x y : LaurentSeries A, coeffMap (IsLocalRing.residue A) y ≠ 0 ∧
        (f : LaurentSeries L) * coeffMap A.subtype y = coeffMap A.subtype x)
    (Φ : LaurentSeries L →+* LaurentSeries L) (Ψ : LaurentSeries A →+* LaurentSeries A)
    (hΦΨ : ∀ y : LaurentSeries A, Φ (coeffMap A.subtype y) = coeffMap A.subtype (Ψ y))
    (hΨ : ∀ y : LaurentSeries A, coeffMap (IsLocalRing.residue A) (Ψ y) = coeffMap
      (IsLocalRing.residue A) y)
    (T : F →+* F) (hT : ∀ f : F, ((T f : F) : LaurentSeries L) = Φ (f : LaurentSeries L))
    (f : F) (hf : f ∈ O) :
    ∃ hTf : T f ∈ O, (⟨T f, hTf⟩ : O) - ⟨f, hf⟩ ∈ IsLocalRing.maximalIdeal O := by
  let s : LaurentSeries A →+* LaurentSeries L := coeffMap A.subtype
  let r : LaurentSeries A →+* LaurentSeries (ResidueField A) := coeffMap (residue A)
  let M : Submonoid (LaurentSeries A) := (nonZeroDivisors (LaurentSeries (ResidueField A))).comap
    r.toMonoidHom
  let B := Localization M
  have hs : Function.Injective s := by
    intro a b h
    apply HahnSeries.ext
    funext n
    exact Subtype.val_injective (congrArg (fun w : LaurentSeries L => w.coeff n) h)
  have hr (d : M) : r (d : LaurentSeries A) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hsUnit (d : M) : IsUnit (s (d : LaurentSeries A)) := by
    apply Ne.isUnit
    intro hz
    have hd : (d : LaurentSeries A) = 0 := hs (hz.trans (map_zero s).symm)
    exact hr d (by rw [hd, map_zero])
  have hrUnit (d : M) : IsUnit (r (d : LaurentSeries A)) := (hr d).isUnit
  let toL := IsLocalization.lift (S := B) hsUnit
  let reduce := IsLocalization.lift (S := B) hrUnit
  have htoL : Function.Injective toL :=
    (IsLocalization.lift_injective_iff (S := B) hsUnit).mpr fun x y =>
      ⟨IsLocalization.eq_of_eq (S := B) hsUnit,
        fun h => congrArg (algebraMap (LaurentSeries A) B) (hs h)⟩
  have hLift (w : F) (x : LaurentSeries A) (d : M)
      (hw : (w : LaurentSeries L) * s (d : LaurentSeries A) = s x) :
      toL (IsLocalization.mk' B x d) = (w : LaurentSeries L) :=
    (IsLocalization.lift_mk'_spec (S := B) hsUnit x (w : LaurentSeries L) d).mpr (by
      rw [mul_comm]
      exact hw.symm)
  obtain ⟨x, y, hy, hfy⟩ := (hO _).1 hf
  let d : M := ⟨y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  let d' : M := ⟨Ψ y, mem_nonZeroDivisors_iff_ne_zero.mpr ((hΨ y).trans_ne hy)⟩
  have hTfy : ((T f : F) : LaurentSeries L) * s d'.val = s (Ψ x) := by
    have h := congrArg Φ hfy
    rw [map_mul, hΦΨ, hΦΨ, ← hT f] at h
    exact h
  have hTf : T f ∈ O := (hO _).2 ⟨Ψ x, d'.val, hr d', hTfy⟩
  let w := IsLocalization.mk' B x d
  let w' := IsLocalization.mk' B (Ψ x) d'
  have hw : toL w = (f : LaurentSeries L) := hLift f x d hfy
  have hw' : toL w' = (T f : LaurentSeries L) := hLift (T f) (Ψ x) d' hTfy
  have hred : reduce w' = reduce w :=
    (IsLocalization.lift_eq_iff (S := B) hrUnit (x := (Ψ x, d')) (y := (x, d))).mpr (by
      change r (Ψ x * y) = r (x * Ψ y)
      simp only [r, map_mul, hΨ])
  refine ⟨hTf, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
  intro hunit
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  obtain ⟨a, b, hb, hvb⟩ := (hO (v : F)).mp v.property
  let e : M := ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩
  have he : toL (IsLocalization.mk' B a e) = ((v : F) : LaurentSeries L) := hLift (v : F) a e hvb
  have hv' : (w' - w) * IsLocalization.mk' B a e = 1 := by
    apply htoL
    rw [map_mul, map_sub, map_one, hw', hw, he]
    exact congrArg (fun z : O => ((z : F) : LaurentSeries L)) hv
  have h := congrArg reduce hv'
  rw [map_mul, map_sub, hred, sub_self, zero_mul, map_one] at h
  exact zero_ne_one h

end ValuationSubring
