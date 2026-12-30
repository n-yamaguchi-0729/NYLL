/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp

/-! # Extending a finite zero locus across an open chart -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Restricting an ideal to a neighbourhood of its support preserves and reflects degree. -/
private theorem rankOnNeighbourhood {X Y T : Scheme.{u}} (p : X ⟶ T)
    (I : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j]
      (inside : (I.support : Set X) ⊆ Set.range j)
    (d : ℕ) :
    IsFiniteLocallyFreeOfRank (I.subschemeι ≫ p) d ↔
      IsFiniteLocallyFreeOfRank ((I.comap j).subschemeι ≫ j ≫ p) d := by
  obtain ⟨e, eq⟩ := I.exists_iso_subscheme_comap_of_support_subset_range j inside
  rw [← Category.assoc (I.comap j).subschemeι, ← eq, Category.assoc]
  constructor
  · intro rank
    have := isFiniteLocallyFreeOfRank_one_of_isIso e.hom
    simpa only [one_mul] using isFiniteLocallyFreeOfRank_comp e.hom (I.subschemeι ≫ p) 1 d
  · intro rank
    have := isFiniteLocallyFreeOfRank_one_of_isIso e.inv
    simpa only [one_mul, Iso.inv_hom_id_assoc] using
      isFiniteLocallyFreeOfRank_comp e.inv (e.hom ≫ I.subschemeι ≫ p) 1 d

theorem exists_I_eq_zeroSchemeIdeal_and_supportedIn_of_support_subset_of_isOpenImmersion
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (U : C.Opens)
    (k : Type u) [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsProper y] [SmoothOfRelativeDimension 1 y] [GeometricallyIrreducible y]
    (i : Y ⟶ pullback c x) (hi : i ≫ pullback.snd c x = y)
    (W₁ : (pullback c x).Opens) [IsOpenImmersion ((i ⁻¹ᵁ W₁).ι ≫ i)]
    (hW₁ : (W₁ : Set ↥(pullback c x)) ⊆ Set.range i.base)
    (hWU : W₁ ≤ (pullback.fst c x) ⁻¹ᵁ U)
    (M : (pullback c x).Modules) (hM : Scheme.Modules.IsInvertible M)
    (σ : 𝟙_ (pullback c x).Modules ⟶ M)
    (hsupp : ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c x)) ⊆ (W₁ : Set
      ↥(pullback c x)))
    (hσ : Scheme.Modules.pullbackUnitHom i σ ≠ 0)
    (g : ℕ) (𝒱 : Y.TwoAffineOpenCover)
    (hχ : (Module.finrank k (𝒱.sectionsOf y ((Scheme.Modules.pullback i).obj M)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf y ((Scheme.Modules.pullback i).obj M)).H1
      = (Module.finrank k (𝒱.sectionsOf y (𝟙_ Y.Modules)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf y (𝟙_ Y.Modules)).H1 + g) :
    ∃ D : RelEffCartierDiv c g x, D.I = Scheme.Modules.zeroSchemeIdeal σ ∧ D.SupportedIn U := by
  let Z := Scheme.Modules.zeroSchemeIdeal σ
  have rank : IsFiniteLocallyFreeOfRank ((Z.comap i).subschemeι ≫ y) g := by
    rw [show Z.comap i = _ from Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal i hM σ]
    have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := y)
    exact (zeroRankOfEuler y (hM.pullback i) _ hσ 𝒱 g hχ).2
  let V := i ⁻¹ᵁ W₁
  have chart : ((Z.comap i).support : Set Y) ⊆ Set.range V.ι := by
    rw [V.range_ι, Scheme.IdealSheafData.support_comap]
    exact fun _ hz => hsupp hz
  have wide : (Z.support : Set ↥(pullback c x)) ⊆ Set.range (V.ι ≫ i) := by
    intro z hz
    obtain ⟨b, rfl⟩ := hW₁ (hsupp hz)
    exact ⟨⟨b, hsupp hz⟩, rfl⟩
  refine ⟨ofFiniteLocallyFreeOfRank c x Z g ?_, rfl, fun _ h => hWU (hsupp h)⟩
  apply (rankOnNeighbourhood (pullback.snd c x) Z _ wide g).mpr
  rw [Scheme.IdealSheafData.comap_comp, Category.assoc, hi]
  exact (rankOnNeighbourhood y (Z.comap i) _ chart g).mp rank

end AlgebraicGeometry.RelEffCartierDiv
