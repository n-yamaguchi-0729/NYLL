/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatKerBaseChangeLeRange
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatBijectiveKerBaseChangeHomHomologyBaseChangeLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Exactness near a fibre of a bounded flat complex
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs.KernelBaseChangeLocalization

universe u

open TensorProduct

namespace P2mB1

theorem ker_le_range_of_conj {A : Type*} [Semiring A]
    {X Y Z X' Y' Z' : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [AddCommMonoid X'] [AddCommMonoid Y'] [AddCommMonoid Z']
    [Module A X] [Module A Y] [Module A Z] [Module A X'] [Module A Y'] [Module A Z']
    (eX : X' ≃ₗ[A] X) (eY : Y' ≃ₗ[A] Y) (eZ : Z' ≃ₗ[A] Z)
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (f' : X' →ₗ[A] Y') (g' : Y' →ₗ[A] Z')
    (hf : f' = (eY.symm : Y →ₗ[A] Y') ∘ₗ f ∘ₗ (eX : X' →ₗ[A] X))
    (hg : g' = (eZ.symm : Z →ₗ[A] Z') ∘ₗ g ∘ₗ (eY : Y' →ₗ[A] Y))
    (h : LinearMap.ker g ≤ LinearMap.range f) :
    LinearMap.ker g' ≤ LinearMap.range f' := by
  rw [hg, hf, LinearEquiv.ker_comp, LinearMap.ker_comp, LinearMap.range_comp,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.map_equiv_eq_comap_symm]
  exact Submodule.comap_mono h

theorem subsingleton_tensor {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (S ⊗[R] M) :=
  inferInstance

end P2mB1
end AlgebraicCurves.Foundations.Algebra.Proofs.KernelBaseChangeLocalization

namespace Module.Flat

open _root_.AlgebraicCurves.Foundations.Algebra.Proofs.KernelBaseChangeLocalization
universe u
open _root_.TensorProduct


open _root_.AlgebraicCurves.Foundations.Algebra.Proofs.KernelBaseChangeLocalization.P2mB1 in
theorem exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (hfib : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S],
        ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S) :=
          by
  let S₀ := Localization.AtPrime 𝔭.asIdeal
  let κ := 𝔭.asIdeal.ResidueField
  let d₀ (i : ℕ) := (d i).baseChange S₀
  let H (i : ℕ) := LinearMap.ker (d (i + 1)) ⧸
    (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype
  have zeroComp (i : ℕ) : d₀ (i + 1) ∘ₗ d₀ i = 0 := by
    change (d (i + 1)).baseChange S₀ ∘ₗ (d i).baseChange S₀ = 0
    rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
  have boundAtPrime (i : ℕ) (hi : n ≤ i) : Subsingleton (S₀ ⊗[R] C i) := by
    let _ := hbd i hi
    infer_instance
  have compare (B : Type u) [CommRing B] [Algebra R B] [Module.Flat R B] (i : ℕ) :=
    Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv
      B (d i) (d (i + 1)) (hdd i)
  have exactAtPrime : ∀ i : ℕ, LinearMap.ker (d₀ (i + 1)) ≤ LinearMap.range (d₀ i) :=
    (Module.Flat.ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range
      (R := S₀) (fun i => S₀ ⊗[R] C i) d₀ zeroComp n boundAtPrime
      (fun i => (compare S₀ i).2.2.2 (hfin i))
      (fun i => ker_le_range_of_conj
        (AlgebraTensorModule.cancelBaseChange R S₀ κ κ (C i))
        (AlgebraTensorModule.cancelBaseChange R S₀ κ κ (C (i + 1)))
        (AlgebraTensorModule.cancelBaseChange R S₀ κ κ (C (i + 1 + 1)))
        _ _ _ _ (LinearMap.baseChange_baseChange (d i)) (LinearMap.baseChange_baseChange (d (i +
          1)))
        (hfib i))).1
  let Hₙ := ∀ i : Fin n, H i
  have : ∀ i : Fin n, Module.Finite R (H i) := fun i => hfin i
  have : Module.Finite R Hₙ := inferInstance
  have : ∀ i : Fin n, Subsingleton (S₀ ⊗[R] H i) :=
    fun i => (compare S₀ i).2.2.1.mp (exactAtPrime i)
  have : Subsingleton (S₀ ⊗[R] Hₙ) :=
    (TensorProduct.piRight R S₀ S₀ (fun i : Fin n => H i)).toEquiv.subsingleton
  obtain ⟨g, hg, vanish⟩ :=
    IsLocalizedModule.exists_subsingleton_away (TensorProduct.mk R S₀ Hₙ 1) 𝔭.asIdeal
  refine ⟨g, hg, fun S _ _ _ i => ?_⟩
  have : Module.Flat R S := IsLocalization.flat S (Submonoid.powers g)
  apply (compare S i).2.2.1.mpr
  by_cases hi : i < n
  · let _ : Subsingleton (LocalizedModule.Away g Hₙ) := vanish
    let e := IsLocalizedModule.linearEquiv (Submonoid.powers g)
      (TensorProduct.mk R S Hₙ 1) (LocalizedModule.mkLinearMap (Submonoid.powers g) Hₙ)
    have : Subsingleton (S ⊗[R] Hₙ) := e.toEquiv.subsingleton
    have : Subsingleton (∀ j : Fin n, S ⊗[R] H j) :=
      (TensorProduct.piRight R S S (fun j : Fin n => H j)).symm.toEquiv.subsingleton
    exact (Function.surjective_eval (β := fun j : Fin n => S ⊗[R] H j) ⟨i, hi⟩).subsingleton
  · let _ : Subsingleton (C (i + 1)) := hbd (i + 1) (by omega)
    change Subsingleton (S ⊗[R] H i)
    dsimp only [H]
    infer_instance

end Module.Flat
end ProofImplementation
