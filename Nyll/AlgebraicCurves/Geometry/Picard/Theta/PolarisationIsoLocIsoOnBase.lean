/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjRelPicardPresheaf
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Local comparison of polarisations over the base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.Polarisation

open RelPicard

theorem nonempty_iso_of_locIsoOnBase_of_pullback_iso_unit_of_forall_bijective
    {T : Type u} [CommRing T] {B : Scheme.{u}} (h : B ⟶ Spec (CommRingCat.of T)) [QuasiCompact h]
      [QuasiSeparated h]
    (hH0 : ∀ (T' : Type u) [CommRing T'] [Algebra T T'],
      let : Algebra T' Γ(pullback h (Scheme.TwoAffineOpenCover.specMap T T'), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd h (Scheme.TwoAffineOpenCover.specMap T T')) ⊤
      Function.Bijective (algebraMap T' Γ(pullback h (Scheme.TwoAffineOpenCover.specMap T T'), ⊤)))
    (e : Spec (CommRingCat.of T) ⟶ B) (he : e ≫ h = 𝟙 _)
    (M M' : B.Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (hloc : LocIsoOnBase h M M')
    (α : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of
      T)).ringCatSheaf)
    (α' : (Scheme.Modules.pullback e).obj M' ≅ SheafOfModules.unit (Spec (CommRingCat.of
      T)).ringCatSheaf) :
    Nonempty (M ≅ M') := by
  let ε : SchemeHomOver (𝟙 _) h := ⟨e, he⟩
  let p := pullback.fst h (𝟙 _)
  have pointed : rigSection h (𝟙 _) ε ≫ p = e :=
    by simp only [p, rigSection, ε, pullback.lift_fst, Category.id_comp]
  let pack (N : B.Modules) (line : Scheme.Modules.IsInvertible N)
      (triv : (Scheme.Modules.pullback e).obj N ≅ 𝟙_ _) :
      RigidifiedLineBundle h ε (𝟙 _) :=
    ⟨_, line.pullback p, ⟨(Scheme.Modules.pullbackAlongFactorizationIso e _ p pointed N).symm ≪≫
      triv⟩⟩
  unfold LocIsoOnBase at hloc
  choose U mem localEq using hloc
  let chart (x : Spec (.of T)) : SchemeHomOver (U x).ι (𝟙 _) :=
    ⟨(U x).ι, Category.comp_id _⟩
  have : ∀ x, IsOpenImmersion (chart x).val := fun x => inferInstanceAs (IsOpenImmersion (U x).ι)
  have cover (x : Spec (.of T)) : ∃ y, x ∈ Set.range (chart y).val.base :=
    ⟨x, ⟨⟨x, mem x⟩, rfl⟩⟩
  have glued : Nonempty ((Scheme.Modules.pullback p).obj M ≅
    (Scheme.Modules.pullback p).obj M') := by
    refine RigidifiedLineBundle.nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections
      T h ε hH0 (𝟙 _) (U := fun x => (U x : Scheme.{u})) (fun x => (U x).ι)
      chart cover (pack M hM α) (pack M' hM' α') ?_
    intro x
    let a := baseChangeSnd h (chart x)
    have factor : (pullbackRestrictIsoRestrict h (U x)).hom ≫ (h ⁻¹ᵁ U x).ι = a ≫ p :=
      (pullbackRestrictIsoRestrict_hom_ι h (U x)).trans (baseChangeSnd_over_curve h (chart x)).symm
    obtain ⟨i⟩ := LFP.transportIso factor (localEq x)
    exact ⟨(Scheme.Modules.pullbackComp a p).app M ≪≫ i ≪≫
      ((Scheme.Modules.pullbackComp a p).app M').symm⟩
  obtain ⟨i⟩ := LFP.transportIso (IsIso.inv_hom_id p) glued
  exact ⟨((Scheme.Modules.pullbackId B).app M).symm ≪≫ i ≪≫ (Scheme.Modules.pullbackId B).app M'⟩

end AlgebraicGeometry.Polarisation
