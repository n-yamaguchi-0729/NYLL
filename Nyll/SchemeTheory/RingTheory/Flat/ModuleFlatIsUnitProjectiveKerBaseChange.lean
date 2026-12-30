/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatIsUnitKerBaseChangeLeRange
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatProjectiveKerBaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Projective initial kernels near a prime
-/

@[expose] public section

section ProofImplementation

namespace Module.Flat

universe u

open _root_.TensorProduct

theorem exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (hfib : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
        Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
        (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
        Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) ∧
        (∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (LinearMap.ker ((d 0).baseChange A)) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (LinearMap.ker ((d 0).baseChange
              𝔭.asIdeal.ResidueField))) := by
  obtain ⟨g, hg, exactAway⟩ :=
    Module.Flat.exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range
      C d hdd n hbd hfin 𝔭 hfib
  let K := LinearMap.ker (d 0)
  let Rₚ := Localization.AtPrime 𝔭.asIdeal
  let data := fun (B : Type u) [CommRing B] [Algebra R B] (hu : IsUnit (algebraMap R B g)) =>
    Module.Flat.projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range
      C d hdd n hbd hfin0 g (Localization.Away g) (exactAway (Localization.Away g)) B hu
  have hgₚ : IsUnit (algebraMap R Rₚ g) :=
    IsLocalization.map_units (M := 𝔭.asIdeal.primeCompl) Rₚ ⟨g, hg⟩
  obtain ⟨-, projectiveₚ, -, bijectiveₚ⟩ := data Rₚ hgₚ
  let eₚ := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) Rₚ) bijectiveₚ
  let _ : Module.Finite R K := hfin0
  have : Module.Projective Rₚ (Rₚ ⊗[R] K) := Module.Projective.of_equiv eₚ.symm
  have : Module.Free Rₚ (Rₚ ⊗[R] K) := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R K := Module.finitePresentation_of_finite R ↥K
  obtain ⟨r, hr, freeAway, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    𝔭.asIdeal.primeCompl (TensorProduct.mk R Rₚ K 1) Rₚ
  let L := Localization.Away r
  let Kₗ := LocalizedModule.Away r K
  have : Module.Free L Kₗ := freeAway
  have rankAfter (B : Type u) [CommRing B] [Algebra R B] [Nontrivial B]
      (hu : IsUnit (algebraMap R B r)) :
      Module.Free B (B ⊗[R] K) ∧ Module.finrank B (B ⊗[R] K) = Module.finrank L Kₗ := by
    let φ : L →+* B := IsLocalization.Away.lift r (g := algebraMap R B) hu
    let : Algebra L B := φ.toAlgebra
    have : IsScalarTower R L B :=
      IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp r hu).symm
    have : Nontrivial L := φ.domain_nontrivial
    let e : B ⊗[L] Kₗ ≃ₗ[B] B ⊗[R] K :=
      ((LocalizedModule.equivTensorProduct (Submonoid.powers r) K).baseChange L B _ _).trans
        (AlgebraTensorModule.cancelBaseChange R L B B K)
    exact ⟨Module.Free.of_equiv e, e.finrank_eq.symm.trans Module.finrank_baseChange⟩
  let κ := 𝔭.asIdeal.ResidueField
  have unitAtResidue (a : R) (ha : a ∉ 𝔭.asIdeal) : IsUnit (algebraMap R κ a) :=
    isUnit_iff_ne_zero.mpr (fun h => ha (Ideal.algebraMap_residueField_eq_zero.mp h))
  obtain ⟨-, -, -, bijectiveκ⟩ := data κ (unitAtResidue g hg)
  let eκ := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) κ) bijectiveκ
  have rankκ := eκ.finrank_eq.symm.trans (rankAfter κ (unitAtResidue r hr)).2
  refine ⟨g * r, 𝔭.isPrime.mul_notMem hg hr, fun A _ _ hu => ?_⟩
  rw [map_mul] at hu
  obtain ⟨finiteA, projectiveA, exactA, bijectiveA⟩ := data A (isUnit_of_mul_isUnit_left hu)
  refine ⟨finiteA, projectiveA, exactA, bijectiveA, fun 𝔮 => ?_⟩
  have : Nontrivial A := 𝔮.nontrivial
  obtain ⟨freeA, rankA⟩ := rankAfter A (isUnit_of_mul_isUnit_right hu)
  let _ : Module.Free A (A ⊗[R] K) := freeA
  let eA := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) bijectiveA
  rw [← Module.rankAtStalk_eq_of_equiv eA, Module.rankAtStalk_eq_finrank_of_free]
  exact rankA.trans rankκ.symm

end Module.Flat
end ProofImplementation
