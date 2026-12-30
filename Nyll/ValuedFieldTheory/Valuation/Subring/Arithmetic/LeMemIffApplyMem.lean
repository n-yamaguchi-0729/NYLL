/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import StacksFrontier.RingTheory.Valuation.Constructions

/-! # Composing valuation subrings along a map out of a residue field -/

@[expose] public section

/-- A valuation subring of the target of a residue homomorphism induces a valuation subring
below the original one. Membership and membership in the nonunits are detected by that map. -/
theorem ValuationSubring.exists_le_forall_mem_iff_apply_mem
    {F : Type*} [Field F] (O : ValuationSubring F)
    {Kbar : Type*} [Field Kbar] (res : O →+* Kbar)
    (hker : IsLocalRing.maximalIdeal O ≤ RingHom.ker res)
    (W : ValuationSubring Kbar) :
    ∃ O' : ValuationSubring F, O' ≤ O ∧
      (∀ x : O, (x : F) ∈ O' ↔ res x ∈ W) ∧
      (∀ x : O, (x : F) ∈ O'.nonunits ↔ res x ∈ W.nonunits) := by
  let r : IsLocalRing.ResidueField O →+* Kbar :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal O) res
      (fun a ha ↦ RingHom.mem_ker.mp (hker ha))
  let B := W.comap r
  let O' : ValuationSubring F := _root_.residueValuationSubring' O B
  have hmem (x : F) : x ∈ O' ↔ ∃ hx : x ∈ O, IsLocalRing.residue O ⟨x, hx⟩ ∈ B := by
    change x ∈ _root_.residueValuationSubring' O B ↔ _
    rw [_root_.mem_residueValuationSubring', _root_.mem_residueValuationSubring]
  have hle : O' ≤ O := fun x hx => ((hmem x).mp hx).choose
  have hmem_residue (x : O) : (x : F) ∈ O' ↔ IsLocalRing.residue O x ∈ B := by
    rw [hmem]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩
  let f : O' →+* B := ((IsLocalRing.residue O).comp (O'.inclusion O hle)).codRestrict B
    (fun x => (hmem_residue (O'.inclusion O hle x)).mp x.property)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (y : IsLocalRing.ResidueField O)
    refine ⟨⟨(x : F), (hmem_residue x).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  let : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hnonunits (x : O') :
      (x : F) ∈ O'.nonunits ↔ res (O'.inclusion O hle x) ∈ W.nonunits := by
    rw [ValuationSubring.coe_mem_nonunits_iff, ← IsLocalRing.maximalIdeal_comap f,
      Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
    exact W.mem_nonunits_comap_iff r (IsLocalRing.residue O (O'.inclusion O hle x))
  refine ⟨O', hle, hmem_residue, ?_⟩
  intro x
  constructor
  · intro hx
    exact (hnonunits ⟨x, O'.nonunits_le hx⟩).mp hx
  · intro hx
    have hxmem : (x : F) ∈ O' := (hmem_residue x).mpr (W.nonunits_le hx)
    exact (hnonunits ⟨x, hxmem⟩).mpr hx
