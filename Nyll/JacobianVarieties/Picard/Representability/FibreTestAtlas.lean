/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimitHomIsLFPFinitePresentation
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimitPresheafULiftOpenImmersionIsLocallySurjective

/-!
# Testing chart coverage on field-valued points

For each finite type test scheme it suffices to cover the images of field-valued
points. A map landing in the open of a chart gives a lift of the restricted
section, even when its source is not of finite type.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.AffineLimit

namespace AlgebraicGeometry.RelPicard

theorem liftInChart {F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)} {T X S : Scheme.{u}}
    {x : uliftYoneda.{u + 1}.obj T ⟶ F} {f : uliftYoneda.{u + 1}.obj X ⟶ F}
    {V : T.Opens} (a : V.toScheme ⟶ X)
    (square : uliftYoneda.{u + 1}.map a ≫ f = uliftYoneda.{u + 1}.map V.ι ≫ x)
    (s : S ⟶ T) (inside : Set.range ⇑s ⊆ (V : Set T)) :
    ∃ b : S ⟶ X, uliftYoneda.{u + 1}.map b ≫ f = uliftYoneda.{u + 1}.map s ≫ x := by
  have image : Set.range ⇑s ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    exact inside
  let t := IsOpenImmersion.lift V.ι s image
  have fac : t ≫ V.ι = s := IsOpenImmersion.lift_fac V.ι s image
  refine ⟨t ≫ a, ?_⟩
  rw [Functor.map_comp, Category.assoc, square, ← Category.assoc, ← Functor.map_comp, fac]

theorem atlasOfFibreTests (R : Type u) [CommRing R] [IsNoetherianRing R]
    (G : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1))
    (sheaf : Presieve.IsSheaf Scheme.zariskiTopology G.overTotal)
    (surj : IsLFPSurj G) (inj : IsLFPInj G)
    {ι : Type u} {X : ι → Scheme.{u}} (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶ G.overTotal)
    (ft : ∀ i, LocallyOfFiniteType (uliftYonedaEquiv (f i)).1)
    (tests : ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv x).1 →
      ∃ (V : ι → T.Opens) (a : ∀ i, (V i).toScheme ⟶ X i),
        (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
          ∃ i, Set.range ⇑s ⊆ (V i : Set T)) ∧
        ∀ i, uliftYoneda.{u + 1}.map (a i) ≫ f i = uliftYoneda.{u + 1}.map (V i).ι ≫ x ∧
          ∀ ⦃S : Scheme.{u}⦄ (s : S ⟶ T) (b : S ⟶ X i),
            LocallyOfFiniteType (s ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map b ≫ f i = uliftYoneda.{u + 1}.map s ≫ x →
            ∃ t : S ⟶ (V i).toScheme, t ≫ (V i).ι = s ∧ t ≫ a i = b) :
    (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
      Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by
  apply presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
    R G sheaf surj inj X f
  · intro i
    let := ft i
    exact homIsLFP_of_locallyOfFinitePresentation R _
  · intro T x hx
    obtain ⟨V, a, points, universal⟩ := tests x hx
    refine ⟨V, a, top_unique ?_, universal⟩
    intro p _
    obtain ⟨i, image⟩ := points (T.residueField p) (T.fromSpecResidueField p)
    rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff] at image
    exact (le_iSup V i) image

end AlgebraicGeometry.RelPicard
