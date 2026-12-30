/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.SmallExtensionIsPicDeformationCocycle
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsoUnitIsPicDeformationCocycle
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsPicDeformationCocyclePullbackEqUnitPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionSubMemRangeD
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsPicDeformationCocycleIso
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.ModulesOrderedAffineCoverCechTrivialisationComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeMemRangeDZero
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineRefinement
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsPicDeformationCocycleAppTopEqUnitAutSection
public import Nyll.SchemeTheory.Affine.SpecSectionMap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsPicDeformationCocycleUnitPullbackUnitIsoZero
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.SchemeTheory.CategoryTheory.Pullback
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading

/-! # Rigidity on the square of an abelian scheme

The difference bundle has a deformation class. We compute both restrictions
of this class using the axes through the chosen section. The cartesian square
itself supplies the restrictions over the quotient ring.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open NeronModelInfra AlgebraicGeometry.Polarisation AlgebraicGeometry.SmallExtension
open IsLocalRing
open Stacks.AlgebraicGeometry.ProperFlatGlobalSections
  (bijective_globalRingHom_of_geometricallyIntegral)

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

section Axes

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (.of R)}
    (e : SchemeHomOver (𝟙 _) f)

private def axis (i : Fin 2) : A ⟶ pullback f f :=
  if i = 0 then pullback.lift (𝟙 A) (f ≫ e.val)
    (by rw [Category.id_comp, Category.assoc, e.property, Category.comp_id])
  else pullback.lift (f ≫ e.val) (𝟙 A)
    (by rw [Category.id_comp, Category.assoc, e.property, Category.comp_id])

private theorem axis_over (i : Fin 2) : axis e i ≫ pullback.fst f f ≫ f = f := by
  rw [← Category.assoc]
  unfold axis
  split <;> simp only [pullback.lift_fst, Category.id_comp, Category.assoc, e.property,
    Category.comp_id]

private theorem alongAxes (M : (pullback f f).Modules)
    (left : Nonempty ((Scheme.Modules.pullback (sliceAt f e)).obj M ≅ 𝟙_ _))
    (right : Nonempty ((Scheme.Modules.pullback (sliceAt f e)).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M) ≅ 𝟙_ _))
    (i : Fin 2) : Nonempty ((Scheme.Modules.pullback (axis e i)).obj M ≅ 𝟙_ _) := by
  let a : A ⟶ pullback f (𝟙 _) := pullback.lift (𝟙 _) f
    (by rw [Category.id_comp, Category.comp_id])
  let swap := (pullbackSymmetry f f).hom
  by_cases h : i = 0
  · have eq : a ≫ sliceAt f e = axis e i := by
      apply pullback.hom_ext <;>
        simp only [axis, ite_eq_left h, a, sliceAt, Category.assoc, pullback.lift_fst,
          pullback.lift_snd, pullback.lift_snd_assoc]
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso _ a _ eq M ≪≫
      (Scheme.Modules.pullback a).mapIso left.some ≪≫ Scheme.Modules.pullbackUnitIso a⟩
  · have eq : a ≫ sliceAt f e ≫ swap = axis e i := by
      apply pullback.hom_ext <;>
        simp only [axis, ite_eq_right h, a, swap, sliceAt, Category.assoc, pullback.lift_fst,
          pullback.lift_snd, pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_fst,
          pullbackSymmetry_hom_comp_snd]
    exact ⟨Scheme.Modules.pullbackAlongFactorizationIso _ a _ eq M ≪≫
      (Scheme.Modules.pullback a).mapIso
        (((Scheme.Modules.pullbackComp (sliceAt f e) swap).app M).symm ≪≫ right.some) ≪≫
      Scheme.Modules.pullbackUnitIso a⟩

private theorem axis_commutes {k : Type} [Field k] {b : Spec (.of k) ⟶ Spec (.of R)}
    {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {u : P ⟶ A} (sq : IsPullback u p f b)
    (d : SchemeHomOver (𝟙 _) p) (hd : d.val ≫ u = b ≫ e.val) (i : Fin 2) :
    axis d i ≫ pullback.map p p f f u u b sq.w.symm sq.w.symm = u ≫ axis e i := by
  have zero : p ≫ b ≫ e.val = u ≫ f ≫ e.val := by
    rw [← Category.assoc u, sq.w, Category.assoc]
  unfold axis
  split <;> apply pullback.hom_ext <;>
    simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Category.id_comp, Category.comp_id, hd, zero]

end Axes

private theorem differenceTrivial {X Y : Scheme.{0}} {M N : X.Modules}
    (h : Scheme.Modules.IsInvertible N) (j : Y ⟶ X)
    (e : (Scheme.Modules.pullback j).obj M ≅ (Scheme.Modules.pullback j).obj N) :
    Nonempty ((Scheme.Modules.pullback j).obj (M ⊗ Scheme.Modules.tensorDual N) ≅ 𝟙_ _) :=
  ⟨Scheme.Modules.pullbackTensorObjIso j _ _ ≪≫ whiskerRightIso e _ ≪≫
    (Scheme.Modules.pullbackTensorObjIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso h.dual.2.some ≪≫ Scheme.Modules.pullbackUnitIso j⟩

theorem
  nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
    {B₁ B₀ : Type} [CommRing B₁] [IsLocalRing B₁] [IsNoetherianRing B₁] [CommRing B₀] [Algebra B₁
      B₀]
    (hπ : Function.Surjective (algebraMap B₁ B₀))
    (hK : RingHom.ker (algebraMap B₁ B₀) * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    (hKm : IsLocalRing.maximalIdeal B₁ * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B₁)}
    (L : RelativeGroupLaw B₁ f) (hA : AbelianSchemePropertyBundle B₁ f)
    {A₀ : Scheme.{0}} {f₀ : A₀ ⟶ Spec (CommRingCat.of B₀)}
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom (algebraMap B₁ B₀))))
    (M M' : (pullback f f).Modules) (hM : Scheme.Modules.IsInvertible M) (hM' :
      Scheme.Modules.IsInvertible M')
    (h0 : Nonempty
      ((Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc,
               pullback.condition, Category.assoc]))).obj M ≅
        (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc,
               pullback.condition, Category.assoc]))).obj M'))
    (h1 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of
      B₁)))))).obj M ≅ 𝟙_ _))
    (h2 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M) ≅ 𝟙_ _))
    (h1' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of
      B₁)))))).obj M' ≅ 𝟙_ _))
    (h2' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of
      B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M') ≅ 𝟙_ _)) :
    Nonempty (M ≅ M') := by
  classical
  let π := algebraMap B₁ B₀
  let I := RingHom.ker π
  have kill (a : B₁) (ha : a ∈ maximalIdeal B₁) (x : I) : a * x.val = 0 := by
    have prod := Ideal.mul_mem_mul ha x.property
    rw [show maximalIdeal B₁ * I = ⊥ from hKm] at prod
    exact Ideal.mem_bot.mp prod
  have small : I ≤ maximalIdeal B₁ := by
    apply IsLocalRing.le_maximalIdeal
    intro top
    have zero : I * I = ⊥ := hK
    rw [top, Ideal.top_mul] at zero
    exact top_ne_bot zero
  have annihilate : I * maximalIdeal B₁ = ⊥ := (mul_comm _ _).trans hKm
  have tors : Module.IsTorsionBySet B₁ I (maximalIdeal B₁ : Set B₁) :=
    fun x a => Subtype.ext (kill a.val a.property x)
  let : Module (ResidueField B₁) I := tors.module
  have : IsScalarTower B₁ (ResidueField B₁) I := tors.isScalarTower
  have : Module.Finite (ResidueField B₁) I :=
    Module.Finite.of_restrictScalars_finite B₁ (ResidueField B₁) I
  have image : LinearMap.range I.subtype = Submodule.restrictScalars B₁ (RingHom.ker π) := by
    rw [Submodule.range_subtype, Submodule.restrictScalars_self]
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace ↥(pullback f f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f)
  let r := Spec.map (CommRingCat.ofHom (residue B₁))
  let p := pullback.snd f r
  let u := pullback.fst f r
  have sq : IsPullback u p f r := IsPullback.of_hasPullback _ _
  let q := pullback.map f₀ f₀ f f g g _ hg.w.symm hg.w.symm
  let v := pullback.map p p f f u u r sq.w.symm sq.w.symm
  let F := pullback.fst f f ≫ f
  let P := pullback.fst p p ≫ p
  have quotient := IsPullback.pullbackMap_of_baseChange hg hg
  have fibre := IsPullback.pullbackMap_of_baseChange sq sq
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  have : IsClosedImmersion r := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  have : IsClosedImmersion u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsClosedImmersion q := MorphismProperty.of_isPullback quotient.flip inferInstance
  have : IsClosedImmersion v := MorphismProperty.of_isPullback fibre.flip inferInstance
  let N := M ⊗ Scheme.Modules.tensorDual M'
  obtain ⟨triv⟩ := differenceTrivial hM' q h0.some
  obtain ⟨cover, ⟨frames⟩⟩ :=
    Scheme.Modules.exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible
      (𝟙 _) N (hM.tensor hM'.dual.1)
  let U := cover.preimage (𝟙 _)
  obtain ⟨classMap, cocycle, closed⟩ := exists_isPicDeformationCocycle_of_cechTrivialisation
    π hπ annihilate small I I.subtype (Submodule.injective_subtype I) image F _ q quotient
    P v fibre U N frames triv
  let e := L.one (𝟙 _)
  have origin : (r ≫ e.val) ≫ f = 𝟙 _ ≫ r := by
    rw [Category.assoc, e.property, Category.comp_id, Category.id_comp]
  let d : SchemeHomOver (𝟙 _) p := ⟨sq.lift _ _ origin, sq.lift_snd _ _ origin⟩
  have hd : d.val ≫ u = r ≫ e.val := sq.lift_fst _ _ origin
  obtain ⟨W, index, refines⟩ := Scheme.OrderedAffineCover.exists_forall_le_preimage_of_compactSpace
    (fun _ : Fin 2 => pullback f f) (axis e) (fun _ => U)
  have natural (i : Fin 2) : axis d i ≫ v = u ≫ axis e i := axis_commutes e sq d hd i
  have refineFibre (i : Fin 2) (a : W.ι) :
      (W.preimage u).U a ≤ axis d i ⁻¹ᵁ (U.preimage v).U (index i a) := by
    change u ⁻¹ᵁ W.U a ≤ axis d i ⁻¹ᵁ (v ⁻¹ᵁ U.U (index i a))
    rw [← Scheme.Hom.comp_preimage, natural, Scheme.Hom.comp_preimage]
    exact fun _ h => refines i a h
  have boundary (i : Fin 2) (ξ : Module.Dual (ResidueField B₁) I) :
      OModulePresheaf.unitPullback (πX := p) (axis d i) (W.preimage u) (U.preimage v)
        (index i) (refineFibre i) 1 (classMap ξ) ∈
        LinearMap.range ((OModulePresheaf.unit p).d (W.preimage u) 0) := by
    have hov : (g ≫ axis e i) ≫ F = f₀ ≫ Spec.map (CommRingCat.ofHom π) := by
      unfold F
      rw [Category.assoc, axis_over]
      exact hg.w
    obtain ⟨w, pull, hw⟩ := exists_isPicDeformationCocycle_pullback_eq_unitPullback
      I I.subtype (fun x y => kill _ (small x.property) y) F f q g P p v u
      (axis e i) (axis_over e i) (quotient.lift _ _ hov) (quotient.lift_fst _ _ hov)
      (axis d i) (natural i) (axis_over d i) U W (index i) (refines i) (refineFibre i)
      N triv classMap cocycle
    obtain ⟨onAxis⟩ := differenceTrivial hM' (axis e i)
      ((alongAxes e M h1 h2 i).some ≪≫ (alongAxes e M' h1' h2' i).some.symm)
    have onUnit := isPicDeformationCocycle_of_iso I I.subtype f p u g W onAxis _ w hw
    have normalized : IsPicDeformationCocycle I I.subtype f p u g W
        (SheafOfModules.unit A.ringCatSheaf) (Scheme.Modules.pullbackUnitIso g) w := by
      have changeFrame (a : (Scheme.Modules.pullback g).obj (SheafOfModules.unit A.ringCatSheaf) ≅
          SheafOfModules.unit A₀.ringCatSheaf)
          (ha : IsPicDeformationCocycle I I.subtype f p u g W _ a w) :
          IsPicDeformationCocycle I I.subtype f p u g W _ (Scheme.Modules.pullbackUnitIso g) w := by
        let j := (⊤ : A₀.Opens).ι
        let delta := (Scheme.Modules.pullbackUnitIso j).symm ≪≫
          (Scheme.Modules.pullback j).mapIso (a.symm ≪≫ Scheme.Modules.pullbackUnitIso g) ≪≫
          Scheme.Modules.pullbackUnitIso j
        obtain ⟨b, hb, eq⟩ :=
          exists_isUnit_appTop_eq_of_bijective_of_surjective_of_ker_le_maximalIdeal
            π hπ small f f₀ g hg.w
            (bijective_globalRingHom_of_geometricallyIntegral f)
            (hA.bijective_specIso_inv_comp_appTop_of_isPullback π f₀ g hg)
            _ (Scheme.Modules.isUnit_unitAutSection ⊤ delta)
        exact isPicDeformationCocycle_of_appTop_eq_unitAutSection I I.subtype f p u g W _ a _
          b _ hb.mul_val_inv eq w ha
      exact changeFrame _ onUnit
    have zero := isPicDeformationCocycle_unit_pullbackUnitIso_zero I I.subtype f p u g W
    have diff := sub_mem_range_d_of_isPicDeformationCocycle_of_isPicDeformationCocycle
      π hπ annihilate small I I.subtype (Submodule.injective_subtype I) image
      f f₀ g hg p u sq W _ _ w 0 normalized zero ξ
    rw [← pull]
    simpa only [LinearMap.zero_apply, sub_zero] using diff
  obtain ⟨pair⟩ := nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
    π annihilate small I I.subtype image F q P v fibre U N triv classMap cocycle (fun ξ =>
      mem_range_d_zero_of_unitPullback_section_mem_range _ p (hA.of_isPullback sq)
        d.val d.property (axis d 0) (axis d 1)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        (U.preimage v) (W.preimage u) (W.preimage u) (index 0) (index 1)
        (refineFibre 0) (refineFibre 1) (classMap ξ) (closed ξ) (boundary 0 ξ) (boundary 1 ξ))
  obtain ⟨a⟩ := hM'.dual.1.dualIsoOfPairing (β_ _ _ ≪≫ pair)
  obtain ⟨b⟩ := hM'.dual.1.dualIsoOfPairing (β_ _ _ ≪≫ hM'.dual.2.some)
  exact ⟨a.symm ≪≫ b⟩

end GoodReductionJacobian.AbelianSchemePropertyBundle
