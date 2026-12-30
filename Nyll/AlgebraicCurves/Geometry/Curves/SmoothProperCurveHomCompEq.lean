/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveOpensHomCompEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.ValuationRingStalkSmoothOfRelativeDimensionOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.CompEqOpenImmersion
import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints

/-! # Extension of an affine curve parametrization to a proper target -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem extend_open_smooth_curve {k : Type u} [Field k]
    {C Y : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (y : Y ⟶ Spec (.of k)) [IsProper y] (U : C.Opens) [Nonempty U]
    (f : (U : Scheme.{u}) ⟶ Y) (hf : f ≫ y = U.ι ≫ c) :
    ∃ g : C ⟶ Y, g ≫ y = c ∧ U.ι ≫ g = f :=
  exists_extension_of_open_valuation_complement c y U.ι f hf
    fun x _ => valuationRing_stalk_of_smoothOfRelativeDimension_one c x

theorem exists_smoothProperCurve_hom_comp_eq_of_ringKrullDim_eq_one
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsProper y] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (hA : ringKrullDim A = 1) (φ : Spec (CommRingCat.of A) ⟶ Y)
    (hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (_ : IsProper c)
      (_ : SmoothOfRelativeDimension 1 c) (_ : IsIntegral C) (ψ : C ⟶ Y), ψ ≫ y = c ∧
      ∀ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ →
        ∃ p : Spec (CommRingCat.of k) ⟶ C, p ≫ c = 𝟙 _ ∧ p ≫ ψ = a ≫ φ := by
  obtain ⟨C, c, proper, smooth, integral, U, f, baseEq, lift⟩ :=
    exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one y A hA φ hφ
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨a, ha⟩ :=
    exists_rationalSection_of_nonempty (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  obtain ⟨p, _, _⟩ := lift a ha
  have : Nonempty U := ⟨p (IsLocalRing.closedPoint k)⟩
  obtain ⟨g, hg, hfg⟩ := extend_open_smooth_curve c y U f baseEq
  refine ⟨C, c, proper, smooth, integral, g, hg, fun b hb => ?_⟩
  obtain ⟨q, hq, eq⟩ := lift b hb
  exact ⟨q ≫ U.ι, (Category.assoc _ _ _).trans hq, by rw [Category.assoc, hfg, eq]⟩

end AlgebraicGeometry
