/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.RingTheory.Flat.FibrewiseCriterion

/-!
# Flatness in a tower of local rings

Apply the local criterion for flatness to the extension of the base maximal ideal.
-/

@[expose] public section

universe u

/-- Flatness over the base and over the closed fibre implies flatness over the intermediate
Noetherian local ring. -/
theorem IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
    [IsNoetherianRing S] [IsNoetherianRing S'] :
    let quotientAlgebra : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    Module.Flat R S' →
    Module.Flat (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    Module.Flat S S' := by
  intro quotientAlgebra hflat hfib
  let I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  let J : Ideal S' := (IsLocalRing.maximalIdeal R).map (algebraMap R S')
  have hmap : I.map (algebraMap S S') = J := by
    dsimp only [I, J]
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S']
  have hsmul : I • (⊤ : Submodule S S') = J.restrictScalars S :=
    (Ideal.smul_top_eq_map I).trans (congrArg (fun K : Ideal S' => K.restrictScalars S) hmap)
  let e : (S' ⧸ (I • (⊤ : Submodule S S'))) ≃ₗ[S] (S' ⧸ J) :=
    (Submodule.quotEquivOfEq _ _ hsmul).trans (Submodule.Quotient.restrictScalarsEquiv S J)
  have : IsScalarTower S (S ⧸ I) (S' ⧸ J) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Flat (S ⧸ I) (S' ⧸ J) := hfib
  have : Module.Flat R S' := hflat
  exact Module.Flat.of_rTensor_subtype_injective_of_flat_quotient S' S' I
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap R S)).ne
    (Stacks.Flatness.NoetherianFibreCriterion.injective_rTensor_subtype_map
      R S S' (IsLocalRing.maximalIdeal R))
    (Module.Flat.of_linearEquiv
      (e.extendScalarsOfSurjective (S := S ⧸ I) Ideal.Quotient.mk_surjective))

theorem IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map
    {R S S' : Type} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
    [IsNoetherianRing S] [IsNoetherianRing S'] :
    let quotientAlgebra : Algebra (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp (le_of_eq
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S S'])))
    Module.Flat R S' →
    Module.Flat (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (S' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S')) →
    Module.Flat S S' := by
  intro quotientAlgebra hflat hfib
  exact IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map_univ
    (R := R) (S := S) (S' := S') hflat hfib
