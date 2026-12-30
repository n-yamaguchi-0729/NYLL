/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Smooth
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyOverField
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeDimensionBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleChartGlobalFunctions
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal

/-!
# Geometric fibers of the smooth locus

Use the specific presentation of a fiber supplied by the genus condition.
The smoothness, properness, dimension and global functions can all be
read from that same cartesian square. This avoids choosing a second
presentation and comparing its cohomology to the first.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase} {F : CurveFamily B hZ}
  {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
  {V : BigFppfOver B integerBase hZ} {v : V ⟶ integerSiteObject B hZ hk}
  {a : integerSiteObject B hZ hk ⟶ F.base} {q : yoneda.obj V ⟶ F.total.obj}

private theorem globalFunctions_fiber (hF : HasUniversallyBijectiveGlobalFunctions B hZ F)
    (sq : IsPullback (ObjectProperty.homMk q : schemeSpace V ⟶ F.total)
      (schemeSpaceMap v) F.toBase (schemeSpaceMap a)) :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫
      ((BigFppfOver.toScheme B integerBase hZ).map v).appTop) := by
  let U := integerSiteObject B hZ hk
  let e := (AlgebraicSpaces.isPullback_fiberProduct B integerBase hZ F.toBase
    (schemeSpaceMap a)).isoIsPullback _ _ sq
  have he : schemeSpaceMap v = e.inv ≫ ObjectProperty.homMk (pullback.snd F.toBase.hom
      (schemeSpaceMap a).hom) := (IsPullback.isoIsPullback_inv_snd _ _ _ _).symm
  have h : Function.Bijective (Space.globalFunctionsMap B integerBase hZ (schemeSpaceMap v)) := by
    rw [he, Space.globalFunctionsMap_comp]
    exact (CurveFamily.globalFunctionsMap_bijective_of_iso e.symm).comp
      (hF (schemeSpace U) (schemeSpaceMap a))
  let g : V.left.obj ⟶ Spec (.of k) := (BigFppfOver.toScheme B integerBase hZ).map v
  let i := Space.globalFunctionsYonedaRingEquiv B integerBase hZ U
  let j := Space.globalFunctionsYonedaRingEquiv B integerBase hZ V
  have hc : ⇑g.appTop.hom ∘ ⇑i =
      ⇑j ∘ ⇑(Space.globalFunctionsMap B integerBase hZ (schemeSpaceMap v)) := by
    funext s
    exact (Space.globalFunctionsMap_val_chart B integerBase hZ (schemeSpaceMap v)
      (Space.idEtaleChart B integerBase hZ U) (Space.idEtaleChart B integerBase hZ V) v
      (by
        change yoneda.map v ≫ 𝟙 _ = 𝟙 _ ≫ yoneda.map v
        rw [Category.comp_id, Category.id_comp]) s).symm
  have hb : Function.Bijective g.appTop.hom := by
    apply (Function.Bijective.of_comp_iff _ i.bijective).mp
    exact (congrArg Function.Bijective hc).mpr (j.bijective.comp h)
  have : IsIso g.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  change IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop)
  infer_instance

/-- A scheme presenting a field fiber of a smooth H0-family is a smooth
proper integral curve, including when the base field has positive characteristic. -/
theorem fiber_properties (hF : IsSmoothH0Family B hZ F)
    (hq : IsPullback q (yoneda.map v) F.toBase.hom (yoneda.map a)) :
    let g : V.left.obj ⟶ Spec (.of k) := (BigFppfOver.toScheme B integerBase hZ).map v
    IsProper g ∧ Smooth g ∧ IsCurve k g := by
  let G := BigFppfOver.toScheme B integerBase hZ
  let g : V.left.obj ⟶ Spec (.of k) := G.map v
  have sq : IsPullback (ObjectProperty.homMk q : schemeSpace V ⟶ F.total)
      (schemeSpaceMap v) F.toBase (schemeSpaceMap a) :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι (IsAlgebraicSpace B integerBase hZ)) hq
  have hp : IsProper g := by
    have hp' : Space.IsProper B integerBase hZ (yoneda.map v) :=
      (Space.isProper_isStableUnderBaseChange B integerBase hZ).of_isPullback sq F.proper
    have : MorphismProperty.IsStableUnderBaseChange
        (MorphismProperty.inverseImage (@IsProper.{u} : MorphismProperty Scheme.{u}) G) :=
      ⟨fun s h => MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @IsProper) (s.map G) h⟩
    exact (MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage (@IsProper.{u} : MorphismProperty Scheme.{u}) G)).mp
      ((Space.presheaf_isProper_iff B integerBase hZ (yoneda.map v)
        (isAlgebraicSpace_yoneda B integerBase hZ _) (isAlgebraicSpace_yoneda B integerBase hZ _)
        (CategoryTheory.Functor.relativelyRepresentable.map yoneda v)).mp hp')
  have hs : Smooth g :=
    (Space.isSmooth_yoneda_map_iff B integerBase hZ v).mp
      ((Space.isSmooth_isStableUnderBaseChange B integerBase hZ).of_isPullback sq hF.1.1)
  have hi : GeometricallyIntegral g :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral k g
      (isGeometricallyNormal_of_smooth g)).out 1 4).mp (globalFunctions_fiber hF.2 sq)
  have hint : IsIntegral V.left.obj := GeometricallyIntegral.isIntegral_of_subsingleton g
  have hd : Space.HasRelativeDimension 1 B integerBase hZ (schemeSpaceMap v).hom := fun x =>
    (Space.hasRelativeDimensionAt_iff_of_isPullback' B integerBase hZ 1 hq.flip F.total.property
      (schemeSpace F.base).property (schemeSpace (integerSiteObject B hZ hk)).property
      (Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B integerBase hZ
        F.finitePresentation.1) x).mpr (hF.1.2 _)
  have hdim := (hasRelativeDimension_schemeSpaceMap_iff_equidimensional B hZ 1 v k rfl
    (inferInstanceAs (LocallyOfFiniteType g)) (inferInstanceAs (Nonempty V.left.obj))).mp
      (by exact_mod_cast hd)
  refine ⟨hp, hs, (isCurve_iff k g).mpr ⟨{ toIsIntegral := hint }, ?_⟩⟩
  simpa only using! hdim.2

end Nyll.ModuliOfCurves
