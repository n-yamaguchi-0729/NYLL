/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading

/-!
# Global functions after base change of an abelian scheme
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

universe u

/-- The base ring gives all functions on any affine-base pullback, uniquely. -/
theorem bijective_specIso_inv_comp_appTop_of_isPullback
    {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    {T : Type u} [CommRing T] (φ : S →+* T)
    {A' : Scheme.{u}} (f' : A' ⟶ Spec (CommRingCat.of T)) (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom := by
  have hb := hA.of_isPullback hg
  have : IsProper f' := hb.proper
  have : Smooth f' := hb.smooth
  have : GeometricallyIntegral f' := hb.geometricallyIntegral_of_commRing
  open Stacks.AlgebraicGeometry.ProperFlatGlobalSections in
  exact bijective_globalRingHom_of_geometricallyIntegral
    f'

/-- Scalar extension gives the structure algebra of global functions. -/
theorem bijective_algebraMap_sections_pullback
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (T : Type u) [CommRing T] [Algebra R T] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R T)) ⊤
    Function.Bijective (algebraMap T Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R T),
      ⊤)) := by
  change Function.Bijective ((Scheme.ΓSpecIso (.of T)).inv ≫
    (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R T)).appLE ⊤ ⊤ le_top).hom
  rw [Scheme.Hom.appLE_top_eq_appTop]
  exact hA.bijective_specIso_inv_comp_appTop_of_isPullback (algebraMap R T) _ _
    (IsPullback.of_hasPullback _ _)

/-- Global functions on a field-valued fibre are constants. -/
theorem bijective_appTop_fibre_of_isPullback
    {T : Type u} [CommRing T] {A₀ : Scheme.{u}} {f₀ : A₀ ⟶ Spec (CommRingCat.of T)}
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {k : Type u} [Field k] (ρ : T →+* k)
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of k)) (i₀ : Ak ⟶ A₀)
    (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fk.appTop).hom := by
  exact h₀.bijective_specIso_inv_comp_appTop_of_isPullback ρ fk i₀ hi₀

end GoodReductionJacobian.AbelianSchemePropertyBundle
