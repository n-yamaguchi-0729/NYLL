/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.LeMemIffApplyMem

/-! # Refining a valuation to a specified restriction -/

@[expose] public section

open IsLocalRing

theorem ValuationSubring.mem_of_forall_mem_iff_of_subset
    {F : Type*} [Field F] (K : Subfield F) (O V : ValuationSubring F)
    (hKV : ∀ e ∈ K, e ∈ O → e ∈ V) (g : F)
    (hg : ∀ V' : ValuationSubring F, (∀ e ∈ K, e ∈ V' ↔ e ∈ O) → g ∈ V') :
    g ∈ V := by
  let W := O.comap K.subtype
  let ι : W →+* V := (K.subtype.comp W.subtype).codRestrict V.toSubring
    (fun x ↦ hKV _ x.val.property x.property)
  let ρ := (residue V).comp ι
  obtain ⟨U, hu, hlocal⟩ := IsLocalRing.exists_factor_valuationRing ρ
  obtain ⟨V', hVV', hmem, hnonunit⟩ := V.exists_le_forall_mem_iff_apply_mem (residue V)
    (fun a ha ↦ RingHom.mem_ker.mpr ((residue_eq_zero_iff _).mpr ha)) U
  have hforward : W ≤ V'.comap K.subtype := by
    intro e he
    let a : W := ⟨e, he⟩
    exact (hmem (ι a)).mpr (hu a)
  have hback : V'.comap K.subtype ≤ W :=
    ValuationSubring.nonunits_le_nonunits.mp fun e he ↦ by
      let a : W := ⟨e, W.nonunits_le he⟩
      let b : U := ρ.codRestrict U.toSubring hu a
      have ha : a ∈ maximalIdeal W := W.coe_mem_nonunits_iff.mp he
      have hb : b ∈ maximalIdeal U :=
        (mem_maximalIdeal b).mpr fun h ↦ (mem_maximalIdeal a).mp ha (hlocal.map_nonunit a h)
      have hres : ρ a ∈ U.nonunits := U.coe_mem_nonunits_iff.mpr hb
      exact (V'.mem_nonunits_comap_iff K.subtype e).mpr ((hnonunit (ι a)).mpr hres)
  exact hVV' (hg V' fun e he ↦
    show (⟨e, he⟩ : K) ∈ V'.comap K.subtype ↔ (⟨e, he⟩ : K) ∈ W from
      ⟨fun hm ↦ hback hm, fun hm ↦ hforward hm⟩)
