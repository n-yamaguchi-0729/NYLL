/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.SchemeTheory.Modules.Differentials.Pullback
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.AffineOpenHom

/-!
# Evaluating differential forms on affine charts

To compare evaluations at a field point, represent the global form on any smaller
affine chart through the point. Functoriality identifies either evaluation with
the one on that chart.
-/

@[expose] public section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

namespace SchemeTheory.TopFormMaps

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AbelianVarieties.NOSProofs.AffineExteriorSections
open SchemeTheory.DifferentialPullback.Construction NeronModelInfra.TopFormOrder

universe u

theorem _root_.AlgebraicGeometry.Scheme.Hom.map_topToSections_eq_topToSections_topFormMap
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U W : X.Opens} (hWU : W ≤ U) :
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
    let : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    ∀ [IsScalarTower A Γ(X, U) Γ(X, W)] (η : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))),
      (f.topDifferentials d).presheaf.map (homOfLE hWU).op (f.topToSections d U η) =
        f.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A A Γ(X, U) Γ(X, W) d η) := by
  intro iU iW iUW tower η
  rw [← emap_eq_topFormMap f d hWU η]
  exact ExteriorSections.resD_top f d hWU η

namespace AffineCharts

open Stacks.AffineAlgebraEquivalence

theorem exists_ringHom_of_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) (hφ : φ.base (IsLocalRing.closedPoint
      F) ∈ U) :
    ∃ ψ : Γ(X, U) →+* F, Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec = φ := by
  have lands : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ φ ⁻¹ᵁ U := by
    intro p _
    change φ.base p ∈ U
    exact (Subsingleton.elim (IsLocalRing.closedPoint F) p) ▸ hφ
  refine ⟨(Spec.preimage (liftToOpen φ lands ≫ hU.isoSpec.hom)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, hU.isoSpec_hom_fromSpec,
    liftToOpen_comp_ι]

theorem ringHom_eq_of_specMap_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [CommRing F] (ψ₁ ψ₂ : Γ(X, U) →+* F)
    (h : Spec.map (CommRingCat.ofHom ψ₁) ≫ hU.fromSpec = Spec.map (CommRingCat.ofHom ψ₂) ≫
      hU.fromSpec) :
    ψ₁ = ψ₂ := by
  apply RingHom.ext
  intro a
  exact congrArg (fun f : Γ(X, U) ⟶ CommRingCat.of F => f.hom a)
    (Spec.map_injective ((cancel_mono hU.fromSpec).mp h))

private lemma evaluate_refinement {K F : Type u} [CommRing K] [Field F] [Algebra K F]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(g.topDifferentials d, ⊤)) {U W : X.Opens} (hu : IsAffineOpen U)
    (hw : IsAffineOpen W) (le : W ≤ U) [Algebra Γ(X, U) F] (ψ : Γ(X, W) →+* F)
    (point : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) F)) ≫ hu.fromSpec =
      Spec.map (CommRingCat.ofHom ψ) ≫ hw.fromSpec)
    (a : ⋀[Γ(X, U)]^d (g.kaehlerPresheaf.obj (op U)))
    (b : ⋀[Γ(X, W)]^d (g.kaehlerPresheaf.obj (op W)))
    (ha : g.topToSections d U a = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (hb : g.topToSections d W b = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    let _ : Algebra K Γ(X, U) := g.sectionsAlgebra U
    let _ : Algebra K Γ(X, W) := g.sectionsAlgebra W
    let _ := ψ.toAlgebra
    ∀ [IsScalarTower K Γ(X, U) F], ∃ _tower : IsScalarTower K Γ(X, W) F,
      topFormMap K K Γ(X, U) F d a = topFormMap K K Γ(X, W) F d b := by
  intro iU iW iF tower
  let _ := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
  have resTower : IsScalarTower K Γ(X, U) Γ(X, W) := tower_sections g le
  have : IsScalarTower Γ(X, U) Γ(X, W) F := by
    apply IsScalarTower.of_algebraMap_eq'
    apply ringHom_eq_of_specMap_comp_fromSpec hu
    change _ = Spec.map (CommRingCat.ofHom
      (ψ.comp (X.presheaf.map (homOfLE le).op).hom)) ≫ _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      hu.map_fromSpec hw, point]
  have via : IsScalarTower K Γ(X, W) F := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq K Γ(X, U) F, IsScalarTower.algebraMap_eq K Γ(X, U) Γ(X, W),
      IsScalarTower.algebraMap_eq Γ(X, U) Γ(X, W) F, RingHom.comp_assoc]
  refine ⟨via, ?_⟩
  have repr : topFormMap K K Γ(X, U) Γ(X, W) d a = b := by
    apply (g.topToSections_bijective_of_isAffineOpen d hw).injective
    rw [← g.map_topToSections_eq_topToSections_topFormMap d le a, ha, hb,
      ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  rw [← repr]
  exact (@topFormMap_topFormMap K K K Γ(X, U) Γ(X, W) F _ _ _ _ _ _ _ _ _ _
    iU iW _ _ iF _ _ iW resTower _ _ via _ _ tower _ d a).symm

end AffineCharts

theorem _root_.AlgebraicGeometry.Scheme.Hom.topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq
    {K : Type u} [CommRing K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(g.topDifferentials d, ⊤))
    (F : Type u) [Field F] [Algebra K F]
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁) [Algebra Γ(X, U₁) F]
    (hKU₁ : let _ : Algebra K Γ(X, U₁) := g.sectionsAlgebra U₁; IsScalarTower K Γ(X, U₁) F)
    (U₂ : X.Opens) (hU₂ : IsAffineOpen U₂) [Algebra Γ(X, U₂) F]
    (hKU₂ : let _ : Algebra K Γ(X, U₂) := g.sectionsAlgebra U₂; IsScalarTower K Γ(X, U₂) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F)) ≫ hU₂.fromSpec)
    (ω₁ : ⋀[Γ(X, U₁)]^d (g.kaehlerPresheaf.obj (op U₁)))
    (hω₁ : g.topToSections d U₁ ω₁ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (ω₂ : ⋀[Γ(X, U₂)]^d (g.kaehlerPresheaf.obj (op U₂)))
    (hω₂ : g.topToSections d U₂ ω₂ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    let _ : Algebra K Γ(X, U₁) := g.sectionsAlgebra U₁
    let _ : Algebra K Γ(X, U₂) := g.sectionsAlgebra U₂
    NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) F d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) F d ω₂ := by
  intro i₁ i₂
  let x := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec
  let p := IsLocalRing.closedPoint F
  have mem : x.base p ∈ (U₁ ⊓ U₂ : X.Opens) := by
    constructor
    · change x.base p ∈ (U₁ : Set X)
      rw [← hU₁.range_fromSpec]
      exact ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F))).base p, rfl⟩
    · change x.base p ∈ (U₂ : Set X)
      rw [← hU₂.range_fromSpec, show x = _ from hx]
      exact ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F))).base p, rfl⟩
  obtain ⟨_, ⟨W, hw, rfl⟩, hp, sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open mem (U₁ ⊓ U₂).is_open'
  obtain ⟨ψ, hψ⟩ := AffineCharts.exists_ringHom_of_mem hw x hp
  obtain ⟨b, hb⟩ := (g.topToSections_bijective_of_isAffineOpen d hw).surjective
    ((g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  have : IsScalarTower K Γ(X, U₁) F := hKU₁
  have : IsScalarTower K Γ(X, U₂) F := hKU₂
  obtain ⟨_, he₁⟩ := AffineCharts.evaluate_refinement g d ω hU₁ hw (fun _ h => (sub h).1) ψ
    hψ.symm ω₁ b hω₁ hb
  obtain ⟨_, he₂⟩ := AffineCharts.evaluate_refinement g d ω hU₂ hw (fun _ h => (sub h).2) ψ
    (hψ.trans hx).symm ω₂ b hω₂ hb
  exact he₁.trans he₂.symm

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Hom

theorem _root_.AlgebraicGeometry.Scheme.Hom.bijective_smul_topFormMap_of_isFrameOn_of_isPullback
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B)))) (d : ℕ)
    [SmoothOfRelativeDimension d gY]
    (U : Y.Opens) (hU : IsAffineOpen U) (s : Γ(gY.topDifferentials d, U)) (hs :
      Scheme.Modules.IsFrameOn s U)
    (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U)))
    (hη : gY.topToSections d U η = s)
    (W : X.Opens) (hW : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U) :
    let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
    ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)],
      Function.Bijective fun c : Γ(X, W) =>
        c • NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η := by
  intro iU iW iUW iA iB iY
  obtain ⟨θ, comm⟩ := exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    gY gX φ hφ.w d
  have : IsIso θ :=
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
      gY gX φ hφ d θ comm
  apply (Function.Bijective.of_comp_iff'
    (gX.topToSections_bijective_of_isAffineOpen d hW) _).mp
  have frame := ((Scheme.Modules.IsFrameOn.pullbackLocalSection φ hs).map_iso
    (asIso θ)).bijective hWU hWU
  rw [← hη, asIso_hom, comm U hU W hW hWU η] at frame
  refine Eq.mpr (congrArg Function.Bijective ?_) frame
  funext c
  exact map_smul (gX.topToSectionsₗ d W) c _

end SchemeTheory.TopFormMaps
