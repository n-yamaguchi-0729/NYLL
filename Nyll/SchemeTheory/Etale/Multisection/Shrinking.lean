/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Shrinking around a section on a closed subscheme

A section of an unramified morphism is open. For affine schemes with
noetherian source we may keep precisely its image in the closed fibre
by inverting one element.
-/

@[expose] public section

namespace Algebra.EtaleMultisection

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [FormallyUnramified A B] [IsNoetherianRing B]

private lemma exists_section_idempotent (σ : B →ₐ[A] A) :
    ∃ e : B, σ e = 1 ∧ ∀ z : B, σ z = 0 → e * z = 0 := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  have hs : Function.Surjective (algebraMap B A) :=
    fun a ↦ ⟨algebraMap A B a, σ.commutes a⟩
  have hi := (FormallyEtale.iff_of_surjective hs).mp (FormallyEtale.of_restrictScalars (R := A))
  obtain ⟨e, he, hk⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (Ideal.fg_of_isNoetherianRing _)).mp hi
  have he0 : σ e = 0 := RingHom.mem_ker.mp (show e ∈ RingHom.ker (algebraMap B A) by
    rw [hk]; exact Ideal.subset_span (Set.mem_singleton _))
  refine ⟨1 - e, by rw [map_sub, map_one, he0, sub_zero], ?_⟩
  intro z hz
  have hz' : z ∈ RingHom.ker (algebraMap B A) := RingHom.mem_ker.mpr hz
  rw [hk, Ideal.mem_span_singleton] at hz'
  obtain ⟨w, rfl⟩ := hz'
  rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]

private lemma exists_section_element (I : Ideal A) (ε : B →ₐ[A] A ⧸ I) :
    ∃ u : B, ε u = 1 ∧ ∀ z : B, ε z = 0 → u * z ∈ I.map (algebraMap A B) := by
  let J := I.map (algebraMap A B)
  have hJ : J ≤ RingHom.ker ε.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ε (algebraMap A B a) = 0
    rw [ε.commutes, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let f := Ideal.Quotient.lift J ε.toRingHom fun _ ha ↦ RingHom.mem_ker.mp (hJ ha)
  have hf (b : B) : f (Ideal.Quotient.mk J b) = ε b := Ideal.Quotient.lift_mk J _ _
  let σ : (B ⧸ J) →ₐ[A ⧸ I] A ⧸ I :=
    { __ := f
      commutes' := by
        intro a
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
        exact (hf (algebraMap A B r)).trans (ε.commutes r) }
  obtain ⟨e, he, hz⟩ := exists_section_idempotent σ
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨u, (hf u).symm.trans he, fun z h ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul]
  exact hz _ ((hf z).trans h)

/-- Shrink a neighbourhood with a section so that the closed fibre is
exactly the original closed subscheme. -/
theorem exists_shrinking (I : Ideal A) (ε : B →ₐ[A] A ⧸ I) :
    ∃ (u : B) (ε' : Localization.Away u →ₐ[A] A ⧸ I),
      RingHom.ker ε'.toRingHom = I.map (algebraMap A (Localization.Away u)) := by
  obtain ⟨u, hu, he⟩ := exists_section_element I ε
  let F := Localization.Away u
  have h : IsUnit (ε u) := hu.symm ▸ isUnit_one
  let ε' : F →ₐ[A] A ⧸ I := IsLocalization.Away.liftAlgHom u h
  have hε' (b : B) : ε' (algebraMap B F b) = ε b := IsLocalization.Away.lift_eq u h b
  refine ⟨u, ε', le_antisymm ?_ ?_⟩
  · rw [← IsLocalization.map_under (Submonoid.powers u) F (RingHom.ker ε'.toRingHom)]
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change ε' (algebraMap B F z) = 0 at hz
    rw [hε'] at hz
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_eq A B F, ← Ideal.map_map]
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit u)).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (he z hz)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ε' (algebraMap A F a) = 0
    rw [ε'.commutes, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

end Algebra.EtaleMultisection
