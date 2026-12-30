/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller

import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.RingHomExtend

/-!
# Valuation extensions preserving a prescribed residue field

A surjective specialization to an algebraically closed field remains
surjective after Chevalley extension. Applied to the constant coefficient
this gives the residue identification for Witt vectors.
-/

@[expose] public section

open IsLocalRing

theorem ValuationSubring.exists_residueField_equiv_of_surjective
    {R k L : Type*} [CommRing R] [IsLocalRing R] [Field k] [IsAlgClosed k] [Field L]
    (f : R →+* L) (hf : Function.Injective f)
    (q : R →+* k) (hq : Function.Surjective q) :
    ∃ (V : ValuationSubring L) (hV : ∀ a, f a ∈ V) (e : k ≃+* ResidueField V),
      (∀ a ∈ maximalIdeal R, f a ∈ V.nonunits) ∧
      ∀ a, e (q a) = residue V ⟨f a, hV a⟩ := by
  let j : R ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  obtain ⟨V, h, ψ, he, hk⟩ :=
    ValuationSubring.exists_ringHom_extend_of_isAlgClosed f.range (q.comp j.symm.toRingHom)
  have hV (a : R) : f a ∈ V := h ⟨a, rfl⟩
  let g := f.codRestrict V hV
  have factor (a : R) : ψ (g a) = q a := by
    have h' := RingHom.congr_fun he (j a)
    exact h'.trans (congrArg q (j.symm_apply_apply a))
  have : IsLocalHom ψ := by
    refine ⟨fun x hx ↦ notMem_maximalIdeal.mp ?_⟩
    rw [← hk, RingHom.mem_ker]
    exact hx.ne_zero
  have onto : Function.Surjective (ResidueField.lift ψ) := by
    intro y
    obtain ⟨a, rfl⟩ := hq y
    exact ⟨residue V (g a), (ResidueField.lift_residue_apply ψ _).trans (factor a)⟩
  let e := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨(ResidueField.lift ψ).injective, onto⟩
  refine ⟨V, hV, e.symm, fun a ha ↦ ?_, fun a ↦ ?_⟩
  · apply (V.coe_mem_nonunits_iff (a := g a)).mpr
    rw [← hk, RingHom.mem_ker, factor, ← RingHom.mem_ker, ker_eq_maximalIdeal q hq]
    exact ha
  · apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact ((ResidueField.lift_residue_apply ψ (g a)).trans (factor a)).symm

namespace WittVector

theorem exists_valuationSubring_residueField_equiv_of_isAlgebraic (p : ℕ) [Fact
  p.Prime] (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] (Ω : Type*) [Field Ω] [Algebra
  (WittVector p k) Ω] [FaithfulSMul (WittVector p k) Ω] [Algebra.IsAlgebraic (WittVector p k) Ω] :
  ∃ (V : ValuationSubring Ω) (hV : ∀ a : WittVector p k, algebraMap (WittVector p k) Ω a ∈ V) (φ :
  k ≃+* IsLocalRing.ResidueField V), (∀ a ∈ IsLocalRing.maximalIdeal (WittVector p k), algebraMap
  (WittVector p k) Ω a ∈ V.nonunits) ∧ ∀ a : WittVector p k, φ (a.coeff 0) = IsLocalRing.residue V
  ⟨algebraMap (WittVector p k) Ω a, hV a⟩ :=
  ValuationSubring.exists_residueField_equiv_of_surjective (algebraMap (WittVector p k) Ω)
    (FaithfulSMul.algebraMap_injective _ _) WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p)

end WittVector
