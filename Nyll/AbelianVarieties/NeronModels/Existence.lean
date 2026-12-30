/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.AbelianVarieties.NeronModels.GroupLaw
public import Nyll.AbelianVarieties.NeronModels.MappingProperty
public import Nyll.AbelianVarieties.NeronModels.ModelFamilies
public import Nyll.AbelianVarieties.NeronModels.Smoothening.Iteration
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Existence of Néron models for abelian varieties -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace NeronModelInfra.Existence.SmoothModelFamilies

open GoodReductionJacobian

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)}

/-- The map on generic fibres induced by a morphism of models. -/
noncomputable abbrev gfMap {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    pullback (u ≫ f) (specGenericFibreInclusion R K) ⟶ pullback f (specGenericFibreInclusion R K) :=
  (genericFibreRestrict R K f (u ≫ f) ⟨u, rfl⟩).val

@[reassoc]
theorem gfMap_snd {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    gfMap K f u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd (u ≫ f) (specGenericFibreInclusion R K) := by
  exact genericFibreRestrict_coe_comp_snd R K f (u ≫ f) ⟨u, rfl⟩

@[reassoc]
theorem gfMap_fst {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    gfMap K f u ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst (u ≫ f) (specGenericFibreInclusion R K) ≫ u := by
  exact genericFibreRestrict_coe_comp_fst R K f (u ≫ f) ⟨u, rfl⟩

/-- A lift of an integral point gives the same point in the target chart. -/
theorem chart_value {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : Y ⟶ X)
    {S : Type u} [CommRing S] [Algebra R S] (F : Type u) [CommRing F]
    [Algebra S F] [Algebra R F] [IsScalarTower R S F] [Algebra K F] [IsScalarTower R K F]
    {x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) f}
    {y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) (u ≫ f)}
    (lifted : y.val ≫ u = x.val) :
    (pointGenericFibre (K := K) (K' := F) y).val ≫ gfMap K f u =
      (pointGenericFibre (K := K) (K' := F) x).val := by
  apply pullback.hom_ext
  · rw [Category.assoc, gfMap_fst, ← Category.assoc, pointGenericFibre_coe_comp_fst,
      Category.assoc, lifted, pointGenericFibre_coe_comp_fst]
  · rw [Category.assoc, gfMap_snd, pointGenericFibre_coe_comp_snd, pointGenericFibre_coe_comp_snd]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem exists_smooth_modelFamily [Smooth gK]
    (M₀ : ModelFamily R K gK) (hfin : Finite M₀.ι)
    (hM₀ : ∀ i, IsSeparated (M₀.str i) ∧ LocallyOfFiniteType (M₀.str i) ∧ QuasiCompact (M₀.str i))
    (hpts : M₀.CatchesIndexOnePoints) :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
        QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  classical
  have generic (i : M₀.ι) : Smooth (pullback.snd (M₀.str i) (specGenericFibreInclusion R K)) := by
    rw [← (M₀.chart i).property]
    infer_instance
  have : ∀ i, LocallyOfFiniteType (M₀.str i) := fun i => (hM₀ i).2.1
  have : ∀ i, QuasiCompact (M₀.str i) := fun i => (hM₀ i).2.2
  choose Y u smooth compact separated iso lift using fun i : M₀.ι =>
    exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension K (M₀.str i) (generic i)
  have invertible (i : M₀.ι) : IsIso (gfMap K (M₀.str i) (u i)) := by
    unfold gfMap
    rw [genericFibreRestrict_coe_eq_pullbackMap (K := K) (M₀.str i) (u i ≫ M₀.str i)
      ⟨u i, rfl⟩ (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)]
    exact iso i
  let family : ModelFamily R K gK := {
    ι := M₀.ι
    X := Y
    str := fun i => u i ≫ M₀.str i
    chart := fun i => NeronModelInfra.schemeHomOverComp
      (genericFibreRestrict R K (M₀.str i) (u i ≫ M₀.str i) ⟨u i, rfl⟩) (M₀.chart i)
    isOpenImmersion_chart := fun i => by
      change IsOpenImmersion (gfMap K (M₀.str i) (u i) ≫ (M₀.chart i).val)
      have := invertible i
      infer_instance }
  refine ⟨family, hfin, ?_, ?_⟩
  · intro i
    have : IsSeparated (M₀.str i) := (hM₀ i).1
    have := separated i
    have := smooth i
    exact ⟨smooth i, inferInstanceAs (IsSeparated (u i ≫ M₀.str i)),
      inferInstanceAs (LocallyOfFiniteType (u i ≫ M₀.str i)), compact i⟩
  · intro S _ _ _ _ _ F _ _ _ _ _ _ _ index target
    obtain ⟨i, x, hx⟩ := hpts S F index target
    obtain ⟨y, hy⟩ := lift i S index x
    refine ⟨i, y, Eq.trans ?_ hx⟩
    apply Subtype.ext
    exact (Category.assoc (pointGenericFibre (K := K) (K' := F) y).val
      (gfMap K (M₀.str i) (u i)) (M₀.chart i).val).symm.trans
      (congrArg (fun a => a ≫ (M₀.chart i).val)
        (chart_value K (M₀.str i) (u i) F (x := x) (y := y) hy))

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem isCommutative_genericFibre
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g) (LAK :
      RelativeGroupLaw K gK)
    (hc : LAK.IsCommutative)
    (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (hemul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
      NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
        LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
          e)) :
    (LB.genericFibre K).IsCommutative := by
  intro T t x y
  apply Subtype.ext
  apply (cancel_mono e.val).mp
  exact congrArg Subtype.val ((hemul t x y).trans
    ((hc t _ _).trans (hemul t y x).symm))

end NeronModelInfra.Existence.SmoothModelFamilies

namespace GoodReductionJacobian.RelativeGroupLaw

open NeronModelInfra.Existence.SmoothModelFamilies

theorem exists_neronModel_of_abelian_variety
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (LAK : RelativeGroupLaw K gK)
    (hAK : AbelianSchemePropertyBundle K gK) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      NeronModelPropertyBundle R K g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
        LB.mul t x y = LB.mul t y x) ∧
      IsIso e.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
            e)) := by
  have : Smooth gK := hAK.smooth
  have : IsProper gK := hAK.proper
  have : GeometricallyIntegral gK := hAK.geometricallyIntegral
  have comm : LAK.IsCommutative :=
     isCommutative_of_isProper_of_geometricallyIntegral LAK
  obtain ⟨charts, finite, good, catches⟩ :=
    exists_modelFamily_finite_catchesIndexOnePoints_of_isProper (R := R) K gK
  obtain ⟨atlas, size, regular, lifts⟩ := exists_smooth_modelFamily K charts finite
    (fun i => ⟨(good i).2.1, (good i).2.2.2⟩) catches
  obtain ⟨B, g, law, cmp, sm, sep, ft, qc, iso, respects, extend⟩ :=
    exists_groupLaw_with_translation_extensions K LAK comm atlas size regular lifts
  have generic : (law.genericFibre K).IsCommutative :=
     isCommutative_genericFibre K law LAK comm cmp respects
  exact ⟨B, g, law, cmp, neronModelPropertyBundle_of_forall_nhds_twist_extension K law extend,
    isCommutative_of_isCommutative_genericFibre K law generic, iso, respects⟩

end GoodReductionJacobian.RelativeGroupLaw
