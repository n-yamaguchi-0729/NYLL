/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealEpiUnitAppTensorInvModulePowShortExact
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner

/-! # Factoring a morphism that vanishes on a closed subscheme -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z : Scheme.{u}}

/-- Restriction to the image detects exactly the same vanishing as restriction to the source. -/
theorem map_image_zero (f : Z ⟶ X) [IsClosedImmersion f] {A B : X.Modules} (s : A ⟶ B)
    (h : (Modules.pullback f).map s = 0) :
    (Modules.pullback f.ker.subschemeι).map s = 0 := by
  have : (Modules.pullback f.toImage).IsEquivalence :=
    Stacks.AlgebraicGeometry.AffineBaseChangeIso.isEquivalence_pullback f.toImage
  let E := pullbackComp f.toImage f.ker.subschemeι ≪≫ pullbackCongr f.toImage_imageι
  apply (Modules.pullback f.toImage).map_injective
  rw [Functor.map_zero]
  apply (cancel_mono (E.hom.app B)).mp
  exact (E.hom.naturality s).trans (by rw [h, comp_zero, zero_comp])

theorem IsLocallyFreeOfRank.lift_vanishing (f : Z ⟶ X) [IsClosedImmersion f]
    {A B : X.Modules} {r : ℕ} (hB : IsLocallyFreeOfRank r B) (s : A ⟶ B)
    (h : (Modules.pullback f).map s = 0) :
    ∃ t : A ⟶ B ⊗ f.ker.module, t ≫ (B ◁ f.ker.moduleι) ≫ (ρ_ B).hom = s := by
  let j := f.ker.subschemeι
  have : (Modules.pushforward j).IsRightAdjoint :=
    (pullbackPushforwardAdjunction j).isRightAdjoint
  have hz : s ≫ (pullbackPushforwardAdjunction j).unit.app B = 0 := by
    refine ((pullbackPushforwardAdjunction j).unit.naturality s).trans ?_
    rw [Functor.comp_map]
    have eq : (Modules.pullback j).map s = 0 := map_image_zero f s h
    rw [eq, Functor.map_zero, comp_zero]
  obtain ⟨_, seq⟩ := f.ker.restriction_exact hB (Iso.refl _)
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' seq.fIsKernel s hz
  refine ⟨t, ?_⟩
  change t ≫ (𝟙 _ ≫ (B ◁ f.ker.moduleι) ≫ (ρ_ B).hom) = s at ht
  rwa [Category.id_comp] at ht

theorem IsInvertible.exists_comp_whiskerLeft_moduleIota_eq_of_pullbackSection_ker_eq_zero
    (f : Z ⟶ X) [IsClosedImmersion f] {L : X.Modules} (hL : IsInvertible L)
    (s : 𝟙_ X.Modules ⟶ L) (hs : pullbackUnitHom f s = 0) :
    ∃ t : 𝟙_ X.Modules ⟶ L ⊗ f.ker.module, t ≫ (L ◁ f.ker.moduleι) ≫ (ρ_ L).hom = s := by
  apply IsLocallyFreeOfRank.lift_vanishing f
    ((isLocallyFreeOfRank_one_iff_isInvertible L).mpr hL) s
  apply (cancel_epi (pullbackUnitIso f).inv).mp
  erw [comp_zero]
  exact hs

end AlgebraicGeometry.Scheme.Modules
