/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.LineBundles.PullbackSectionIdealPowModuleIsoSmoothLocus
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.IdealPowerSumEulerCharacteristic
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-! # Signed products of marked sections -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

private theorem lineProduct {X : Scheme.{u}} {ι : Type*} (F : ι → X.Modules)
    (line : ∀ i, Scheme.Modules.IsInvertible (F i)) (l : List ι) :
    Scheme.Modules.IsInvertible (l.foldr (fun j M => F j ⊗ M) (𝟙_ X.Modules)) := by
  induction l with
  | nil => exact Scheme.Modules.IsInvertible.unit _
  | cons j _ ih => exact (line j).tensor ih

private theorem regroup {X : Scheme.{u}} {ι : Type*} (P Q : ι → X.Modules) (l : List ι) :
    Nonempty (l.foldr (fun j M => (P j ⊗ Q j) ⊗ M) (𝟙_ X.Modules) ≅
      l.foldr (fun j M => P j ⊗ Q j ⊗ M) (𝟙_ X.Modules)) := by
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons j _ ih => exact ih.map fun i => (Iso.refl (P j ⊗ Q j) ⊗ᵢ i) ≪≫ (α_ _ _ _)

open Scheme.Modules.TwistComparison in
theorem isInvertible_and_nonempty_pullback_iso_foldr_sectionTwist_tensor_of_range_subset
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {m : ℕ} (σ : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hσ : ∀ j, Set.range (σ j).val ⊆ (U : Set C)) (pos neg : Fin m → ℕ)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) :
    Scheme.Modules.IsInvertible
        ((List.finRange m).foldr
          (fun j M =>
            (sectionTwist c (σ j) t (pos j) ⊗ ((sectionIdeal c (σ j) t) ^ (neg j)).module) ⊗ M)
          (𝟙_ (pullback c t).Modules)) ∧
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj
          ((List.finRange m).foldr
            (fun j M =>
              (sectionTwist c (σ j) t (pos j) ⊗ ((sectionIdeal c (σ j) t) ^ (neg j)).module) ⊗ M)
            (𝟙_ (pullback c t).Modules)) ≅
        (List.finRange m).foldr
          (fun j M =>
            (sectionTwist c (σ j) t' (pos j) ⊗ ((sectionIdeal c (σ j) t') ^ (neg j)).module) ⊗ M)
          (𝟙_ (pullback c t').Modules)) := by
  constructor
  · refine lineProduct (fun j => sectionTwist c (σ j) t (pos j) ⊗
      ((sectionIdeal c (σ j) t) ^ neg j).module) ?_ (List.finRange m)
    intro j
    have line := isInvertible_sectionIdeal_of_range_subset c (σ j) U (hσ j) t
    exact (line.pow (pos j)).isInvertible_invModule.tensor (line.pow (neg j)).isInvertible_module
  · refine foldCorrespond (baseChangeSnd c ψ) (List.finRange m)
      (fun j M => (sectionTwist c (σ j) t (pos j) ⊗ (sectionIdeal c (σ j) t ^ neg j).module) ⊗ M)
      (fun j M => (sectionTwist c (σ j) t' (pos j) ⊗ (sectionIdeal c (σ j) t' ^ neg j).module) ⊗ M)
      (A := 𝟙_ (pullback c t).Modules) (B := 𝟙_ (pullback c t').Modules)
      ⟨Scheme.Modules.pullbackUnitIso _⟩ ?_
    intro j _ _ h
    exact pair (baseChangeSnd c ψ) (pair (baseChangeSnd c ψ)
      (nonempty_pullback_sectionTwist_iso_of_range_subset R c (σ j) U (hσ j) ψ (pos j))
      (nonempty_pullback_sectionIdeal_pow_module_iso_of_smoothLocus R c U (σ j) (hσ j) ψ
        (neg j))) h

theorem eulerChar_sectionsOf_pullback_foldr_sectionTwist_tensor_eq_add_sum
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {m : ℕ} (σ : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hσ : ∀ j, Set.range (σ j).val ⊆ (U : Set C)) (pos neg : Fin m → ℕ)
    {k : Type u} [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (J : (pullback c t).IdealSheafData) (y : J.subscheme ⟶ Spec (CommRingCat.of k)) [IsProper y]
    (hIJ : ∀ j, ((sectionIdeal c (σ j) t).comap J.subschemeι).IsInvertible) (r : Fin m → ℕ)
    (hZ : ∀ j, IsFinite (((sectionIdeal c (σ j) t).comap J.subschemeι).subschemeι ≫ y))
    (hdeg : ∀ j (x : Spec (CommRingCat.of k)), (((sectionIdeal c (σ j) t).comap
      J.subschemeι).subschemeι ≫ y).finrank x = r j)
    (𝒲 : (J.subscheme).TwoAffineOpenCover) :
    (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback J.subschemeι).obj
        ((List.finRange m).foldr
          (fun j M => (sectionTwist c (σ j) t (pos j) ⊗ ((sectionIdeal c (σ j) t) ^ (neg
            j)).module) ⊗ M)
          (𝟙_ (pullback c t).Modules)))).H0 : ℤ)
      - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback J.subschemeι).obj
        ((List.finRange m).foldr
          (fun j M => (sectionTwist c (σ j) t (pos j) ⊗ ((sectionIdeal c (σ j) t) ^ (neg
            j)).module) ⊗ M)
          (𝟙_ (pullback c t).Modules)))).H1
      = (Module.finrank k (𝒲.sectionsOf y (𝟙_ (J.subscheme).Modules)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y (𝟙_ (J.subscheme).Modules)).H1
        + ∑ j : Fin m, ((pos j : ℤ) - (neg j : ℤ)) * (r j : ℤ) := by
  let I := fun j => sectionIdeal c (σ j) t
  obtain ⟨i⟩ := regroup (fun j => (I j ^ pos j).invModule)
    (fun j => (I j ^ neg j).module) (List.finRange m)
  let f := J.subschemeι
  open Scheme.IdealSheafData.IsInvertible in
  have sum := eulerChar_sectionsOf_pullback_foldr_pow_invModule_tensor_pow_module_tensor_eq_add_sum
    f y I (fun j => isInvertible_sectionIdeal_of_range_subset c (σ j) U (hσ j) t)
    hIJ r hZ hdeg pos neg (𝟙_ _) (Scheme.Modules.IsInvertible.unit _) 𝒲
  refine (𝒲.eulerNumber_iso y ((Scheme.Modules.pullback f).mapIso i)).trans (sum.trans ?_)
  exact congrArg (fun z : ℤ => z + ∑ j, ((pos j : ℤ) - neg j) * r j)
    (𝒲.eulerNumber_iso y (Scheme.Modules.pullbackUnitIso f))

end AlgebraicGeometry.RelPicard
