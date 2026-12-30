/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Module.SurjectivityLocusOpen
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Surjectivity after base change on a principal neighbourhood
-/

@[expose] public section

open TensorProduct

universe u

/-- A surjective fibre of a linear map with finite target extends to a principal neighbourhood
over which all scalar extensions of the map are surjective. -/
theorem Module.exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField
    {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R)
    (hf : Function.Surjective (f.baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Function.Surjective (f.baseChange A) := by
  obtain ⟨hsame, hopen, haway⟩ := f.surjectivityLocus_eq_and_isOpen_and_surjective_away
  have hmem : 𝔭 ∈ {p : PrimeSpectrum R |
      Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl f)} := by
    rw [hsame]
    exact hf
  obtain ⟨_, ⟨g, rfl⟩, hg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen 𝔭 hmem
  let B := Localization.Away g
  let eM := LocalizedModule.equivTensorProduct (Submonoid.powers g) M
  let eN := LocalizedModule.equivTensorProduct (Submonoid.powers g) N
  have hB : Function.Surjective (f.baseChange B) := by
    intro y
    obtain ⟨x, hx⟩ := haway g hsub (eN.symm y)
    refine ⟨eM x, ?_⟩
    rw [← eN.apply_symm_apply y, ← hx]
    induction x using LocalizedModule.induction_on with
    | _ x t =>
      simp only [eM, eN, LocalizedModule.equivTensorProduct_apply_mk, LocalizedModule.map_mk,
        LinearMap.baseChange_tmul]
  refine ⟨g, hg, fun A _ _ hu y => ?_⟩
  let lift : B →+* A := IsLocalization.Away.lift (g := algebraMap R A) g hu
  let : Algebra B A := lift.toAlgebra
  let : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := A)
    fun r => (IsLocalization.Away.lift_eq (S := B) g hu r).symm
  have hA := LinearMap.baseChange_surjective A hB
  rw [LinearMap.baseChange_baseChange] at hA
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R B A A N
  obtain ⟨x, hx⟩ := hA (e.symm y)
  exact ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R B A A M x, e.symm.injective hx⟩
