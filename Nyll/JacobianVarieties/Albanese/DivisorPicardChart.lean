/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.OverTotalRepresentation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.OpenChartPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.OpensRangeSubsetIffSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorTwistModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalProper
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!+# The concrete divisor chart as an open subscheme of the Picard scheme

The chart map classifies the actual twist of the universal divisor plus an
auxiliary divisor. Its inverse onto an open subset of the representing Picard
scheme is obtained from the divisor chart's proven universal property.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Albanese

private theorem poincare_coordinates
    {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) P)
    {T : Scheme.{u}} (a : T ⟶ P.P) :
    uliftYonedaEquiv.{u + 1, u, u + 1} (uliftYoneda.{u + 1}.map a ≫
      classArrow h.poincare h.poincare_mem) =
      h.representableBy.overTotal.homEquiv a := by
  erw [← uliftYonedaEquiv_naturality _ a.op, classArrow, Equiv.apply_symm_apply]

private theorem open_chart_of_section {X P : Scheme.{u}} (a : X ⟶ P) (V : P.Opens)
    (s : (V : Scheme.{u}) ⟶ X) (baseEq : s ≫ a = V.ι)
    (lift : ∃ t : X ⟶ (V : Scheme.{u}), t ≫ V.ι = a ∧ t ≫ s = 𝟙 _) :
    IsOpenImmersion a ∧ ∃ (U : P.Opens) (i : X ≅ (U : Scheme.{u})), a = i.hom ≫ U.ι := by
  obtain ⟨t, ht, split⟩ := lift
  have inverse : s ≫ t = 𝟙 _ := (cancel_mono V.ι).mp
    ((Category.assoc s t V.ι).trans ((congrArg (s ≫ ·) ht).trans
      (baseEq.trans (Category.id_comp _).symm)))
  let chart : X ≅ (V : Scheme.{u}) := ⟨t, s, split, inverse⟩
  refine ⟨?_, V, chart, ht.symm⟩
  have : IsIso t := chart.isIso_hom
  exact ht ▸ IsOpenImmersion.comp t V.ι

/-- For the actual universal divisor and auxiliary divisor, the locus where
the chart cohomology vanishes maps by an open immersion to the representing
Picard scheme. Both the locus and its inverse chart are constructed. -/
theorem exists_divisorPicardChart
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g e : ℕ) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) (g + e) ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) (g + e) ⊗ Dγ.idealModule))).H1 = 1)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    (D : RelEffCartierDiv c g y) (hD : D.IsUniversal)
    {P : RelativePic0Designation R c} [LocallyOfFiniteType P.toBase]
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) P) :
    ∃ (DY : RelEffCartierDiv c (g + e) y) (UY : Y.Opens),
      DY.I = D.I * (Dγ.pullbackAlong y (Category.comp_id y)).I ∧
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ Y),
        Set.range ⇑s ⊆ (UY : Set Y) ↔
          ∀ (𝒲 : (pullback (pullback.snd c y) s).TwoAffineOpenCover),
            Subsingleton (𝒲.sectionsOf (fibreAt c y s)
              (fibreModule c y s (DY.twistModule c ε ⊗ chartFactor ε (g + e) Dγ y))).H1) ∧
      (let M : RigidifiedLineBundle c ε y := ⟨DY.twistModule c ε,
          (DY.isInvertible_twistModule_and_nonempty_pullback_iso c ε).1,
          (DY.isInvertible_twistModule_and_nonempty_pullback_iso c ε).2⟩
        let hm : FibrewiseAlgEquivZero M := fun k _ _ s =>
          DY.isAlgEquivZero_twistModule_fibre c ε k s
        let L := M.pullbackAlong
          (⟨UY.ι, rfl⟩ : SchemeHomOver (UY.ι ≫ y) y)
        let hL := (algEquivZeroCut c ε).pullback_mem y (UY.ι ≫ y)
          (⟨UY.ι, rfl⟩ : SchemeHomOver (UY.ι ≫ y) y) M hm
        let α := h.classify (UY.ι ≫ y) L hL
        IsOpenImmersion α.val ∧
          ∃ (V : P.P.Opens) (i : (UY : Scheme.{u}) ≅ (V : Scheme.{u})),
            α.val = i.hom ≫ V.ι) := by
  have : IsProper y := hD.isProper
  obtain ⟨DY, hDY⟩ := RelEffCartierDiv.exists_I_eq_mul D
    (Dγ.pullbackAlong y (Category.comp_id y))
  obtain ⟨UY, hUY⟩ := exists_opens_range_subset_iff_forall_subsingleton_H1_fibre R c ε h𝔉 y
    (DY.twistModule c ε ⊗ chartFactor ε (g + e) Dγ y)
    ((DY.isInvertible_twistModule_and_nonempty_pullback_iso c ε).1.tensor
      (chartFactor_line ε (g + e) Dγ y))
  refine ⟨DY, UY, hDY, hUY, ?_⟩
  intro M hm L hL α
  let coordinates := classArrow h.poincare h.poincare_mem
  have finite : LocallyOfFiniteType (uliftYonedaEquiv coordinates).1 := by
    unfold coordinates classArrow
    erw [Equiv.apply_symm_apply]
    exact inferInstanceAs (LocallyOfFiniteType P.toBase)
  obtain ⟨V, inverse, _, compatible, lift⟩ :=
    divisorChart_pullback R c ε h𝔉 g e Dγ hχ y D hD DY hDY M hm (Iso.refl _) UY hUY
      coordinates finite
  have represents : uliftYoneda.{u + 1}.map α.val ≫ coordinates =
      uliftYoneda.{u + 1}.map UY.ι ≫ classArrow M hm := by
    exact (compareClasses h.poincare h.poincare_mem M hm α
      (⟨UY.ι, rfl⟩ : SchemeHomOver (UY.ι ≫ y) y)).mpr (h.classify_spec _ L hL)
  apply open_chart_of_section α.val V inverse
  · apply h.representableBy.overTotal.homEquiv.injective
    rw [← poincare_coordinates h (inverse ≫ α.val), ← poincare_coordinates h V.ι]
    apply congrArg uliftYonedaEquiv.{u + 1, u, u + 1}
    rw [Functor.map_comp, Category.assoc, represents]
    exact compatible
  · have ft : LocallyOfFiniteType (α.val ≫ (uliftYonedaEquiv coordinates).1) := by
      unfold coordinates classArrow
      erw [Equiv.apply_symm_apply]
      change LocallyOfFiniteType (α.val ≫ P.toBase)
      rw [α.property]
      infer_instance
    exact lift α.val (𝟙 _) ft
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact represents.symm)

end JacobianVarieties.Albanese
