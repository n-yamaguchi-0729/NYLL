/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Place smul eq and sub mem nonunits of smul eq of comap eq
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_smul_eq_and_sub_mem_nonunits_of_smul_eq_of_comap_eq

open AlgebraicCurve
open scoped Pointwise

theorem _root_.AlgebraicCurve.Place.smul_eq_and_sub_mem_nonunits_of_smul_eq_of_comap_eq
    {κ : Type*} [Field κ] {F : Type*} [Field F] [Algebra κ F]
    {κ' : Type*} [Field κ'] [Algebra κ κ']
    {F' : Type*} [Field F'] [Algebra κ' F'] [Algebra F F'] [Algebra κ F']
    [IsScalarTower κ F F'] [IsScalarTower κ κ' F']
    (σ : F ≃ₐ[κ] F) (σ' : F' ≃ₐ[κ'] F')
    (hσ : ∀ f : F, σ' (algebraMap F F' f) = algebraMap F F' (σ f))
    (P : Place κ F) (P' : Place κ' F')
    (hP' : P'.toValuationSubring.comap (algebraMap F F') = P.toValuationSubring)
    (hrat : ∀ x : F', x ∈ P'.toValuationSubring →
      ∃ c : κ', x - algebraMap κ' F' c ∈ P'.toValuationSubring.nonunits)
    (hfix : σ' • P' = P') :
    σ • P = P ∧ ∀ e : F, e ∈ P.toValuationSubring → σ e - e ∈ P.toValuationSubring.nonunits := by
  let i := algebraMap F F'
  have over (x : F) : i x ∈ P'.toValuationSubring ↔ x ∈ P.toValuationSubring :=
    SetLike.ext_iff.mp hP' x
  have pull : P'.toValuationSubring.comap σ'.toRingEquiv.toRingHom =
      P'.toValuationSubring := by
    apply ValuationSubring.ext
    intro y
    have mem := Place.mem_aut_image σ' P'.toValuationSubring y
    rw [← Place.smul_toValuationSubring, hfix] at mem
    exact mem
  constructor
  · apply Place.ext
    apply ValuationSubring.ext
    intro z
    obtain ⟨x, rfl⟩ := σ.surjective z
    have stable : σ' (i x) ∈ P'.toValuationSubring ↔ i x ∈ P'.toValuationSubring :=
      SetLike.ext_iff.mp pull (i x)
    rw [show σ' (i x) = i (σ x) from hσ x, over, over] at stable
    exact (Place.mem_aut_image σ P.toValuationSubring x).trans stable.symm
  · intro x hx
    obtain ⟨c, hc⟩ := hrat _ ((over x).mpr hx)
    have moved : σ' (i x - algebraMap κ' F' c) ∈ P'.toValuationSubring.nonunits :=
      (P'.toValuationSubring.mem_nonunits_comap_iff σ'.toRingEquiv.toRingHom
        (i x - algebraMap κ' F' c)).mp
        (by rw [pull]; exact hc)
    unfold i at moved hc
    rw [map_sub, σ'.commutes, hσ] at moved
    rw [← hP', ValuationSubring.mem_nonunits_comap_iff, map_sub]
    simpa only [sub_sub_sub_cancel_right] using sub_mem moved hc

end AlgebraicCurves.Places.Proofs.Place_smul_eq_and_sub_mem_nonunits_of_smul_eq_of_comap_eq
end ProofImplementation
