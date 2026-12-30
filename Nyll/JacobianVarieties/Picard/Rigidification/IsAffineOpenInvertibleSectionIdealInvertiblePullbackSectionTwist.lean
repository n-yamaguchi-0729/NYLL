/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Nyll.AlgebraicCurves.RelativeDivisors.IsAffineOpen
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
import StacksFrontier.AlgebraicGeometry.Properties.FiniteSetInAffineOpen

/-! # Trivializing the section ideal and its twists on affine opens -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- An affine neighbourhood of the image suffices even for an immersion. -/
theorem affineAroundLift {X Y : Scheme.{u}} (j : X ⟶ Y) [IsImmersion j]
    (F : Finset X) (W : Y.Opens) (aff : IsAffineOpen W) (inside : ∀ x ∈ F, j x ∈ W) :
    ∃ V : X.Opens, IsAffineOpen V ∧ ∀ x ∈ F, x ∈ V := by
  let P := j ⁻¹ᵁ W
  have : IsAffine (W : Scheme.{u}) := aff
  have finite : Set.Finite (P.ι ⁻¹' (F : Set X)) :=
    F.finite_toSet.preimage P.ι.isOpenEmbedding.injective.injOn
  obtain ⟨B, affine, covers⟩ := exists_isAffineOpen_of_isImmersion_of_isAffine (j ∣_ W) finite
  refine ⟨P.ι ''ᵁ B, affine.image_of_isOpenImmersion P.ι, ?_⟩
  intro x hx
  let z : ↥P := ⟨x, inside x hx⟩
  exact ⟨z, covers (show z ∈ P.ι ⁻¹' (F : Set X) from hx), rfl⟩

theorem exists_affineCover_invertible_ideals_and_sectionTwist_pullback_iso
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (hεU : Set.range ε.val ⊆ (U : Set C))
    (hcov : ∀ (V : (Spec (CommRingCat.of R)).affineOpens) (F : Finset ↥U),
      (∀ x ∈ F, (U.ι ≫ c) x ∈ (V : (Spec (CommRingCat.of R)).Opens)) →
      ∃ W : (↑U : Scheme.{u}).Opens, IsAffineOpen W ∧
        W ≤ (U.ι ≫ c) ⁻¹ᵁ (V : (Spec (CommRingCat.of R)).Opens) ∧
        ∀ x ∈ F, x ∈ W)
    (r g e : ℕ)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) (Duniv : RelEffCartierDiv c g y)
    (hDunivU : Duniv.SupportedIn U)
    (huniv : ∀ ⦃T : Scheme.{u}⦄ (g' : T ⟶ Spec (CommRingCat.of R))
      (D : RelEffCartierDiv c g g'), D.SupportedIn U →
        ∃! φ : {φ : T ⟶ Y // φ ≫ y = g'}, PullsBackOver Duniv φ.val φ.property D)
    {ι : Type u} (X : ι → Scheme.{u})
    (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal)
    (hj : ∀ i, ∃ j : X i ⟶ Y, IsOpenImmersion j ∧ j ≫ y = (uliftYonedaEquiv (f i)).1)
    (Dγ : ι → RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hDγU : ∀ i, (Dγ i).SupportedIn U) :
    (∀ (i : ι) (F : Finset (X i)), ∃ U : (X i).Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
    (∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)), (sectionIdeal c ε t).IsInvertible) ∧
    (∀ (i : ι) ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)),
      ((Dγ i).pullbackAlong t (Category.comp_id t)).I.IsInvertible) ∧
    (∀ ⦃T T' : Scheme.{u}⦄ {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      (ψ : SchemeHomOver t' t),
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (sectionTwist c ε t r) ≅
        sectionTwist c ε t' r)) := by
  classical
  refine ⟨?_, by intro T t; exact isInvertible_sectionIdeal_of_range_subset c ε U hεU t,
    by
      intro i T t
      exact RelEffCartierDiv.isInvertible_I_of_supportedIn U _
        ((hDγU i).pullbackAlong t (Category.comp_id t)),
    by intro T T' t t' ψ; exact nonempty_pullback_sectionTwist_iso_of_range_subset R c ε U hεU ψ r⟩
  intro i F
  obtain ⟨j, openChart, _⟩ := hj i
  have neighbourhood := RelEffCartierDiv.exists_isAffineOpen_of_finset_of_universal_supportedIn
    c U hcov g y Duniv hDunivU huniv ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨W, affine, _, contains⟩ := neighbourhood (F.image j.base) (fun _ _ => trivial)
  exact affineAroundLift j F W affine fun x hx => contains _ (Finset.mem_image_of_mem _ hx)

end AlgebraicGeometry.RelPicard
