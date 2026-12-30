/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf

import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
import Nyll.JacobianVarieties.Picard.Cohomology.FibreEulerCharEqIsClopenSetOfFibreEulerCharEq
import Lean.Elab.Tactic.Omega

/-!
# Uniform rank of first cohomology of the fibres

The Euler characteristic of the unit sheaf is constant on a connected base.
If zeroth cohomology has rank one, first cohomology has constant rank.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.RelPicard

/-- A proper flat family with one-dimensional geometric global sections has constant
first-cohomology rank. -/
theorem exists_forall_finrank_H1_unit_fibreAt_eq_of_finrank_H0_eq_one
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c] [Flat c]
    (𝒱 : C.TwoAffineOpenCover)
    (hH0 : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H0 = 1) :
    ∃ g : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H1 = g := by
  let S := Spec (CommRingCat.of R)
  let M := SheafOfModules.unit (pullback c (𝟙 S)).ringCatSheaf
  obtain ⟨existsEuler, isClopenEuler⟩ :=
    exists_fibre_eulerChar_eq_and_isClopen_setOf_fibre_eulerChar_eq
    R c 𝒱 (𝟙 S) M (Scheme.Modules.IsInvertible.unit _)
  have : PreconnectedSpace S :=
    ⟨(PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum R)).isPreconnected⟩
  let η : S := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨χ, hχ⟩ := existsEuler η
  have hχAll := (isClopenEuler χ).eq_univ ⟨η, hχ⟩
  refine ⟨(1 - χ).toNat, ?_⟩
  intro k _ _ x 𝒲
  have hχx := (Set.eq_univ_iff_forall.mp hχAll (x.base (IsLocalRing.closedPoint k))) k x rfl 𝒲
  obtain ⟨h₀, h₁⟩ := 𝒲.finrank_sectionsOf_H0_H1_congr (fibreAt c (𝟙 S) x)
    (Scheme.Modules.pullbackUnitIso (pullback.fst (pullback.snd c (𝟙 S)) x))
  erw [h₀, h₁] at hχx
  unfold Scheme.unitModule at hχx
  rw [hH0 k x 𝒲] at hχx
  dsimp only [S] at hχx
  omega

end AlgebraicGeometry.RelPicard
