/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Free
import StacksFrontier.RingTheory.Artinian.Basic

/-!
# Stalk ranks preserved by local equivalences

Compares ranks at stalks using module equivalences after localization.
-/

@[expose] public section

section Module_rankAtStalk_eq_of_forall_localizedModule_equiv

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_rankAtStalk_eq_of_forall_localizedModule_equiv

open TensorProduct

universe u

namespace RankAtStalkLocallyIso

section UnitsBaseChange

variable {A : Type*} [CommRing A] (S : Submonoid A) (T : Type*) [CommRing T] [Algebra A T]
  (X : Type*) [AddCommGroup X] [Module A X]

/-- The tensor equivalence induced by localization when every denominator acts as a unit. -/
noncomputable def tensorLocalizedModuleEquiv (hT : ∀ s : S, IsUnit (algebraMap A T s)) :
    T ⊗[A] X ≃ₗ[T] T ⊗[A] LocalizedModule S X :=
  LinearEquiv.ofBijective ((LocalizedModule.mkLinearMap S X).baseChange T) (by
    let L := Localization S
    let : Algebra L T := (IsLocalization.lift (S := L) (g := algebraMap A T) hT).toAlgebra
    have : IsScalarTower A L T := IsScalarTower.of_algebraMap_eq fun a =>
      (IsLocalization.lift_eq (S := L) hT a).symm
    let e : T ⊗[A] X ≃ₗ[T] T ⊗[A] LocalizedModule S X :=
      (AlgebraTensorModule.cancelBaseChange A L T T X).symm ≪≫ₗ
        LinearEquiv.baseChange L T _ _ (LocalizedModule.equivTensorProduct S X).symm ≪≫ₗ
        TensorProduct.equivOfCompatibleSMul A L T T (LocalizedModule S X)
    have eq : (LocalizedModule.mkLinearMap S X).baseChange T = e.toLinearMap := by
      apply AlgebraTensorModule.ext
      intro t x
      change (LocalizedModule.mkLinearMap S X).baseChange T (t ⊗ₜ[A] x) = e (t ⊗ₜ[A] x)
      simp only [e, LinearEquiv.trans_apply, LinearMap.baseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
        LocalizedModule.equivTensorProduct, LinearEquiv.symm_symm, IsBaseChange.equiv_tmul,
        one_smul]; rfl
    rw [eq]
    exact e.bijective)

end UnitsBaseChange

section Artinian

variable (k : Type*) [Field k] (B : Type*) [CommRing B] [Algebra k B] [IsArtinianRing B]
  (V : Type*) [AddCommGroup V] [Module B V] [Module k V] [IsScalarTower k B V] [Module.Finite k V]

/-- The scalar action of the ground field on the Artinian decomposition. -/
private noncomputable def splitModule [Fintype (PrimeSpectrum B)] :
    V ≃ₗ[k] ((q : PrimeSpectrum B) → Localization.AtPrime q.asIdeal ⊗[B] V) := by
  classical
  exact ((TensorProduct.lid B V).symm ≪≫ₗ
    (PrimeSpectrum.toPiLocalizationEquiv B).toLinearEquiv.rTensor V ≪≫ₗ
    TensorProduct.piLeft B V (fun q : PrimeSpectrum B =>
      Localization.AtPrime q.asIdeal)).restrictScalars k

theorem finrank_eq_sum_finrank_localization [Fintype (PrimeSpectrum B)] :
    Module.finrank k V =
      ∑ q : PrimeSpectrum B, Module.finrank k (Localization.AtPrime q.asIdeal ⊗[B] V) := by
  let e := splitModule k B V
  have : ∀ q : PrimeSpectrum B, Module.Finite k (Localization.AtPrime q.asIdeal ⊗[B] V) :=
    fun q => Module.Finite.of_surjective ((LinearMap.proj q).comp e.toLinearMap)
      ((Function.surjective_eval q).comp e.surjective)
  exact e.finrank_eq.trans (Module.finrank_pi_fintype k)

omit [Module.Finite k V] in
theorem finrank_eq_of_forall_localization_equiv (W : Type*) [AddCommGroup W] [Module B W]
    [Module k W] [IsScalarTower k B W] [Module.Finite k W]
    (H : ∀ q : PrimeSpectrum B, Nonempty
      (Localization.AtPrime q.asIdeal ⊗[B] V ≃ₗ[k] Localization.AtPrime q.asIdeal ⊗[B] W)) :
    Module.finrank k V = Module.finrank k W := by
  classical
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let compare := LinearEquiv.piCongrRight fun q => (H q).some
  exact ((splitModule k B V).trans (compare.trans (splitModule k B W).symm)).finrank_eq

end Artinian

end RankAtStalkLocallyIso

open RankAtStalkLocallyIso in
theorem _root_.Module.rankAtStalk_eq_of_forall_localizedModule_equiv
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite R M] [Module.Flat R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [Module.Finite R N] [Module.Flat R N] (s : Set A) (hs : Ideal.span s = ⊤)
    (H : ∀ h ∈ s, Nonempty
      (LocalizedModule (Submonoid.powers h) M ≃ₗ[A] LocalizedModule (Submonoid.powers h) N)) :
    Module.rankAtStalk (R := R) M = Module.rankAtStalk N := by
  funext p
  let k := p.asIdeal.ResidueField
  let B := k ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing B := finite_dimensional_algebra_is_artinian k B
  let left := Algebra.IsPushout.cancelBaseChange R k A B M
  let right := Algebra.IsPushout.cancelBaseChange R k A B N
  have : Module.Finite k (B ⊗[A] M) := Module.Finite.equiv left.symm
  have : Module.Finite k (B ⊗[A] N) := Module.Finite.equiv right.symm
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  refine left.finrank_eq.symm.trans (Eq.trans ?_ right.finrank_eq)
  apply finrank_eq_of_forall_localization_equiv k B
  intro q
  let Q := q.asIdeal.comap (algebraMap A B)
  have miss : ¬ s ⊆ Q := fun le =>
    Ideal.comap_ne_top _ q.isPrime.ne_top (top_unique (hs.ge.trans (Ideal.span_le.mpr le)))
  obtain ⟨a, ha, away⟩ := Set.not_subset.mp miss
  obtain ⟨e⟩ := H a ha
  let T := Localization.AtPrime q.asIdeal
  have unit : IsUnit (algebraMap A T a) := by
    rw [IsScalarTower.algebraMap_apply A B T]
    exact IsLocalization.map_units T (⟨algebraMap A B a, away⟩ : q.asIdeal.primeCompl)
  have denom (b : Submonoid.powers a) : IsUnit (algebraMap A T b) := by
    obtain ⟨n, eq⟩ := (Submonoid.mem_powers_iff _ a).mp b.property
    rw [← eq, map_pow]
    exact unit.pow n
  let identify (X : Type u) [AddCommGroup X] [Module A X] :=
    (AlgebraTensorModule.cancelBaseChange A B T T X).trans
      (tensorLocalizedModuleEquiv (.powers a) T X denom)
  exact ⟨((identify M).trans ((LinearEquiv.baseChange A T _ _ e).trans
    (identify N).symm)).restrictScalars k⟩

end Module_rankAtStalk_eq_of_forall_localizedModule_equiv
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

end Module_rankAtStalk_eq_of_forall_localizedModule_equiv

section Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor

/-!
# Stalk ranks after shrinking a basic open
-/

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor

universe u

open TensorProduct

theorem _root_.Module.exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (𝔭 : PrimeSpectrum R) (g : R) (hg : g ∉ 𝔭.asIdeal)
    (hproj : ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
      Module.Projective A (A ⊗[R] M)) :
    ∃ g' : R, g' ∉ 𝔭.asIdeal ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') → IsUnit (algebraMap R
        A g)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') →
        ∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (A ⊗[R] M) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] M) := by
  let Rₚ := Localization.AtPrime 𝔭.asIdeal
  have hgₚ : IsUnit (algebraMap R Rₚ g) :=
    IsLocalization.map_units (M := 𝔭.asIdeal.primeCompl) Rₚ ⟨g, hg⟩
  have : Module.Projective Rₚ (Rₚ ⊗[R] M) := hproj Rₚ hgₚ
  have : Module.Free Rₚ (Rₚ ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨r, hr, freeAway, rankAway⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    𝔭.asIdeal.primeCompl (TensorProduct.mk R Rₚ M 1) Rₚ
  let L := Localization.Away r
  let Mₗ := LocalizedModule.Away r M
  let κ := 𝔭.asIdeal.ResidueField
  let eκ := AlgebraTensorModule.cancelBaseChange R Rₚ κ κ M
  have rankκ : Module.finrank L Mₗ = Module.finrank κ (κ ⊗[R] M) := by
    have h := Module.finrank_baseChange (R := κ) (S := Rₚ) (M' := Rₚ ⊗[R] M)
    exact rankAway.trans (h.symm.trans eκ.finrank_eq)
  refine ⟨g * r, 𝔭.isPrime.mul_notMem hg hr, ?_, ?_⟩
  · intro A _ _ hu
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · intro A _ _ hu 𝔮
    rw [map_mul] at hu
    let φ : L →+* A := IsLocalization.Away.lift r (g := algebraMap R A)
      (isUnit_of_mul_isUnit_right hu)
    let : Algebra L A := φ.toAlgebra
    have : IsScalarTower R L A := IsScalarTower.of_algebraMap_eq'
      (IsLocalization.Away.lift_comp r (isUnit_of_mul_isUnit_right hu)).symm
    have : Nontrivial A := 𝔮.nontrivial
    have : Nontrivial L := φ.domain_nontrivial
    have : Module.Free L Mₗ := freeAway
    let eA : A ⊗[L] Mₗ ≃ₗ[A] A ⊗[R] M :=
      ((LocalizedModule.equivTensorProduct (Submonoid.powers r) M).baseChange L A _ _).trans
        (AlgebraTensorModule.cancelBaseChange R L A A M)
    have : Module.Free A (A ⊗[R] M) := Module.Free.of_equiv eA
    rwa [Module.rankAtStalk_eq_finrank_of_free, ← eA.finrank_eq, Module.finrank_baseChange]

end Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

end Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
