/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme

public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FinrankModulesPullbackEq

/-! # Section dimensions on isomorphic fibres -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem rankOnIso {k : Type u} [Field k] {A B : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) (p : B ⟶ A) [IsIso p] (q : B ⟶ Spec (.of k))
    (over : p ≫ f = q) (M : A.Modules) :
    Module.finrank k ((toOModulePresheaf q ((Modules.pullback p).obj M)).obj ⊤) =
    Module.finrank k ((toOModulePresheaf f M).obj ⊤) := by
  subst q
  exact (OModulePresheaf.pullbackSectionsEquiv f p M ⊤).symm.finrank_eq

private theorem rankOfCoefficients {k : Type u} [Field k] {A : Scheme.{u}}
    (f : A ⟶ Spec (.of k)) {L M : A.Modules} (e : L ≅ M) :
    Module.finrank k ((toOModulePresheaf f L).obj ⊤) =
    Module.finrank k ((toOModulePresheaf f M).obj ⊤) :=
  (LinearEquiv.ofBijective ((toOModulePresheafHom f e.hom).app ⊤)
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))).finrank_eq

theorem geomFibreH0Finrank_eq_of_isPullback
    {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    {X A' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : A' ⟶ Spec (CommRingCat.of S'))
    (c : A' ⟶ X) (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom φ)))
    (M : X.Modules) (M' : A'.Modules) (e : (Scheme.Modules.pullback c).obj M ≅ M')
    (K : Type u) [Field K] (sK : S' →+* K) :
    Scheme.Modules.geomFibreH0Finrank f' M' K sK = Scheme.Modules.geomFibreH0Finrank f M K (sK.comp
      φ) := by
  let a := Spec.map (CommRingCat.ofHom sK)
  let b := Spec.map (CommRingCat.ofHom (sK.comp φ))
  let p := Limits.pullback.fst f' a
  let q := Limits.pullback.snd f' a
  have outer : IsPullback (p ≫ c) q f b := by
    unfold b
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact IsPullback.paste_horiz (IsPullback.of_hasPullback f' a) hc
  have standard := IsPullback.of_hasPullback f b
  let u := IsPullback.isoIsPullback _ _ outer standard
  have fst : u.hom ≫ Limits.pullback.fst f b = p ≫ c :=
    IsPullback.isoIsPullback_hom_fst _ _ outer standard
  have snd : u.hom ≫ Limits.pullback.snd f b = q :=
    IsPullback.isoIsPullback_hom_snd _ _ outer standard
  let compare := (Modules.pullback p).mapIso e.symm ≪≫ (pullbackComp p c).app M ≪≫
    (pullbackCongr fst.symm).app M ≪≫ ((pullbackComp u.hom _).app M).symm
  exact (rankOfCoefficients q compare).trans
    (rankOnIso _ u.hom q snd ((Modules.pullback (Limits.pullback.fst f b)).obj M))

end AlgebraicGeometry.Scheme.Modules
