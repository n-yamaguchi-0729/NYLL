/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricallyConnectedProperBijectiveAppTop
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality

/-! # Global functions detected by the generic fibre over a normal affine base -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

private theorem scalar_of_finite_embedding
    {R K B : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B] [Algebra R B] [Module.Finite R B]
    (e : B →ₐ[R] K) (he : Function.Injective e) :
    Function.Bijective (algebraMap R B) := by
  constructor
  · intro a b h
    apply IsFractionRing.injective R K
    rw [← e.commutes, ← e.commutes, h]
  · intro b
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((Algebra.IsIntegral.isIntegral
      (R := R) b).map e)
    exact ⟨r, he ((e.commutes r).trans hr)⟩

theorem geometricallyConnected_of_isProper_of_flat_of_bijective_appTop_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] [Flat f]
    (hK : Function.Bijective
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).appTop) :
    GeometricallyConnected f := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let π := pullback.fst f t
  let q := pullback.snd f t
  have : IsDominant t := ⟨Scheme.Hom.affineSpecMap_denseRange_of_injective _
    (IsFractionRing.injective R K)⟩
  have : IsSchemeTheoreticallyDominant t := .of_isDominant t
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have : IsIso q.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hK
  let uR := (Scheme.ΓSpecIso (.of R)).inv
  let uK := (Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop
  let : Algebra R Γ(X, ⊤) := (uR ≫ f.appTop).hom.toAlgebra
  have : Module.Finite R Γ(X, ⊤) :=
    (finite_appTop_of_isProper_of_isNoetherianRing f).comp
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso uR).2)
  have square : (uR ≫ f.appTop) ≫ π.appTop ≫ inv uK = CommRingCat.ofHom (algebraMap R K) := by
    rw [← Category.assoc, ← (isPushout_specPullbackSections (A := K) f).w]
    change (CommRingCat.ofHom (algebraMap R K) ≫ uK) ≫ inv uK = _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let e : Γ(X, ⊤) →ₐ[R] K :=
    { (π.appTop ≫ inv uK).hom with
      commutes' := fun r => congrArg (fun b => b.hom r) square }
  have emb : Function.Injective e :=
    (ConcreteCategory.bijective_of_isIso (inv uK)).1.comp (π.app_injective ⊤)
  have : IsIso (uR ≫ f.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (scalar_of_finite_embedding e emb)
  have : IsIso f.appTop := IsIso.of_isIso_comp_left uR _
  exact geometricallyConnected_of_isProper_of_bijective_appTop f
    (ConcreteCategory.bijective_of_isIso _)

theorem geometricallyConnected_of_geometricallyConnected_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] [Flat f]
    [GeometricallyReduced (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))] :
    GeometricallyConnected f := by
  apply geometricallyConnected_of_isProper_of_flat_of_bijective_appTop_pullback_snd K f
  let q := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let k := (Scheme.ΓSpecIso (.of K)).inv
  have : IsIso (k ≫ q.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K q
  have : IsIso q.appTop := IsIso.of_isIso_comp_left k _
  exact ConcreteCategory.bijective_of_isIso q.appTop

end AlgebraicGeometry
