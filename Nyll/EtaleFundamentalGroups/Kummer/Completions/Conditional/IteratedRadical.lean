module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.IteratedCompletion
public import Nyll.EtaleFundamentalGroups.Kummer.IteratedRadical.CompletionBaseChange
public import Nyll.EtaleFundamentalGroups.Completions.FiniteEtale.ChosenFactor
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection

/-!
# Completion of conditional iterated radicals

An inactive stage in the height-two root cover has exponent one.  Its
radicand need not belong to the closed point, but the stage is canonically
the base ring.  This file extends the completion and chosen-factor producers
to the precise condition used by that presentation:

`a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1`.

The completed base is Noetherian by Stacks 0316, so the general finite
local algebra comparison applies to the completed cover.
The closed-point comparison is exposed as one application-shaped pair for
completion pushout consumers.
-/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open scoped TensorProduct

universe u

/-- A uniquely chosen finite etale local factor over the completed conditional
iterated root cover is the base change of the explicit lift of its actual
residue extension.

The base for the lift is the completed original ring `Ahat`, while the left
tensor factor is the full completed root cover `Bhat`.  Consequently inactive
exponent-one stages require no closed-point hypothesis on their radicands. -/
theorem
    exists_baseChange_chosenFactorAlgEquiv_iteratedRadicalCompletion_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i,
      a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
    let Bhat := iteratedRadical Ahat r n
      (fun i ↦ algebraMap A Ahat (a i))
    let hstageHat : ∀ i,
        algebraMap A Ahat (a i) ∈ IsLocalRing.maximalIdeal Ahat ∨
          n i = 1 := fun i ↦ by
      rcases hstage i with ha | hOne
      · left
        rw [AdicCompletion.maximalIdeal_eq_map]
        exact Ideal.mem_map_of_mem (algebraMap A Ahat) ha
      · exact Or.inr hOne
    letI : IsLocalRing Bhat :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n _ hn hstageHat
    ∀ {D : Type u} [CommRing D] [Algebra Bhat D]
      [Algebra Ahat D] [IsScalarTower Ahat Bhat D]
      [Module.Finite Bhat D] [Algebra.Etale Bhat D],
      ∀ (q : Ideal D) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal Bhat)],
        ∀ (hunique : ∀ Q : Ideal D, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal Bhat) → Q = q),
          letI : Module.Finite Ahat Bhat :=
            finite_iteratedRadical n _ hn
          letI : Module.FaithfullyFlat Ahat Bhat :=
            faithfullyFlat_iteratedRadical n _ hn
          letI : Algebra.IsIntegral Ahat Bhat :=
            Algebra.IsIntegral.of_finite Ahat Bhat
          letI : IsLocalHom (algebraMap Ahat Bhat) :=
            Algebra.IsIntegral.isLocalHom Ahat Bhat
          letI : IsAdicComplete (IsLocalRing.maximalIdeal Bhat) Bhat :=
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := Ahat) (B := Bhat)
              (IsLocalRing.maximalIdeal Ahat).fg_of_isNoetherianRing
          letI : IsLocalRing D :=
            isLocalRing_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap Bhat D) :=
            isLocalHom_of_unique_prime_over_maximal q hunique
          letI : Module.FaithfullyFlat Bhat D :=
            faithfullyFlat_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap Ahat D) := by
            rw [IsScalarTower.algebraMap_eq Ahat Bhat D]
            infer_instance
          let k := IsLocalRing.ResidueField Ahat
          let kB := IsLocalRing.ResidueField Bhat
          let l := IsLocalRing.ResidueField D
          let eResidue : k ≃ₐ[k] kB :=
            AlgEquiv.ofBijective (Algebra.ofId k kB)
              (residueFieldMap_bijective_iteratedRadical_of_mem_or_eq_one
                n (fun i ↦ algebraMap A Ahat (a i)) hn hstageHat)
          letI : Module.Finite k kB :=
            Module.Finite.equiv eResidue.toLinearEquiv
          letI : Module.Finite k l := Module.Finite.trans kB l
          letI : Algebra.IsSeparable k kB :=
            AlgEquiv.Algebra.isSeparable eResidue
          letI : Algebra.IsSeparable k l :=
            Algebra.IsSeparable.trans k kB l
          Nonempty
            ((Bhat ⊗[Ahat] Stacks.ArtinianGaloisLift.Lift Ahat l) ≃ₐ[Bhat] D) := by
  dsimp only
  intro D _ _ _ _ _ _ q _ _ hunique
  let Ahat := AdicCompletion (IsLocalRing.maximalIdeal A) A
  let Bhat := iteratedRadical Ahat r n
    (fun i ↦ algebraMap A Ahat (a i))
  have hstageHat : ∀ i,
      algebraMap A Ahat (a i) ∈ IsLocalRing.maximalIdeal Ahat ∨
        n i = 1 := fun i ↦ by
    rcases hstage i with ha | hOne
    · left
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem (algebraMap A Ahat) ha
    · exact Or.inr hOne
  let : IsLocalRing Bhat :=
    isLocalRing_iteratedRadical_of_mem_or_eq_one n _ hn hstageHat
  let : Module.Finite Ahat Bhat := finite_iteratedRadical n _ hn
  let : Module.FaithfullyFlat Ahat Bhat :=
    faithfullyFlat_iteratedRadical n _ hn
  let : Algebra.IsIntegral Ahat Bhat :=
    Algebra.IsIntegral.of_finite Ahat Bhat
  let : IsLocalHom (algebraMap Ahat Bhat) :=
    Algebra.IsIntegral.isLocalHom Ahat Bhat
  let : IsAdicComplete (IsLocalRing.maximalIdeal Bhat) Bhat :=
    isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := Ahat) (B := Bhat)
      (IsLocalRing.maximalIdeal Ahat).fg_of_isNoetherianRing
  let : IsLocalRing D :=
    isLocalRing_of_unique_prime_over_maximal q hunique
  let : IsLocalHom (algebraMap Bhat D) :=
    isLocalHom_of_unique_prime_over_maximal q hunique
  let : Module.FaithfullyFlat Bhat D :=
    faithfullyFlat_of_unique_prime_over_maximal q hunique
  let : IsLocalHom (algebraMap Ahat D) := by
    rw [IsScalarTower.algebraMap_eq Ahat Bhat D]
    infer_instance
  let k := IsLocalRing.ResidueField Ahat
  let kB := IsLocalRing.ResidueField Bhat
  let l := IsLocalRing.ResidueField D
  let eResidue : k ≃ₐ[k] kB :=
    AlgEquiv.ofBijective (Algebra.ofId k kB)
      (residueFieldMap_bijective_iteratedRadical_of_mem_or_eq_one
        n (fun i ↦ algebraMap A Ahat (a i)) hn hstageHat)
  let : Module.Finite k kB :=
    Module.Finite.equiv eResidue.toLinearEquiv
  let : Module.Finite k l := Module.Finite.trans kB l
  let : Algebra.IsSeparable k kB :=
    AlgEquiv.Algebra.isSeparable eResidue
  let : Algebra.IsSeparable k l := Algebra.IsSeparable.trans k kB l
  exact exists_baseChange_finiteEtaleResidueLift_algEquiv_of_residue_bijective
    (R := Ahat) (B := Bhat) (D := D)
    (residueFieldMap_bijective_iteratedRadical_of_mem_or_eq_one
      n (fun i ↦ algebraMap A Ahat (a i)) hn hstageHat)

end EtaleFundamentalGroups.Kummer

end
