/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import all Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Tactic.Algebraize
public import Mathlib.Tactic.TermCongr
public import Mathlib.Tactic.Set
public import Batteries.Tactic.OpenPrivate

import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Computing the rank at a point of the flat locus

Localize the affine chart chosen by the rank definition at the point itself.
Its local spectrum factors through every open neighbourhood of the point.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct

universe u

private theorem rank_of_local_tensor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (p : PrimeSpectrum A)
    (flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] B))))) :
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] B)))).finrank (closedPoint _) =
      Module.rankAtStalk (R := A) B p := by
  let R := Localization.AtPrime p.asIdeal
  have : Module.Flat R (R ⊗[A] B) :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp flat)
  have : Module.Free R (R ⊗[A] B) := Module.free_of_flat_of_isLocalRing
  rw [finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free,
    Module.rankAtStalk_eq_finrank_tensorProduct]
  rfl

theorem finrank_morphismRestrict_eq_finrank
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] (W : S.Opens) [Flat (f ∣_ W)] (s : S) (hs : s ∈ W) :
    (f ∣_ W).finrank ⟨s, hs⟩ = f.finrank s := by
  let i := S.affineOpenCover.idx s
  let T := Spec (S.affineOpenCover.X i)
  let ι : T ⟶ S := S.affineOpenCover.f i
  let t : T := (S.affineOpenCover.covers s).choose
  have at_s : ι t = s := (S.affineOpenCover.covers s).choose_spec
  let g := pullback.snd f ι
  have : IsAffine (pullback f ι) := isAffine_of_isAffineHom g
  let A := Γ(T, ⊤)
  let B := Γ(pullback f ι, ⊤)
  let : Algebra A B := g.appTop.hom.toAlgebra
  have : Module.Finite A B := g.finite_appTop
  let p : PrimeSpectrum A := T.isoSpec.hom t
  let R := Localization.AtPrime p.asIdeal
  let u := Spec.map (CommRingCat.ofHom (algebraMap A R))
  let j := u ≫ T.isoSpec.inv ≫ ι
  let z : Spec (CommRingCat.of R) := closedPoint R
  have uz : u z = p := PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal R p.asIdeal)
  have jz : j z = s := by
    unfold j
    rw [comp_apply, comp_apply, uz]
    unfold p
    rw [← comp_apply, ← comp_apply, Iso.hom_inv_id_assoc]
    exact at_s
  have image : Set.range j.base ⊆ Set.range W.ι.base := by
    rw [Opens.range_ι]
    have eq : j ⁻¹ᵁ W = ⊤ := preimage_eq_top_of_closedPoint_mem j
      (show j z ∈ W from jz.symm ▸ hs)
    rintro _ ⟨v, rfl⟩
    change v ∈ j ⁻¹ᵁ W
    rw [eq]
    trivial
  let k := IsOpenImmersion.lift W.ι j image
  have kj : k ≫ W.ι = j := IsOpenImmersion.lift_fac _ _ _
  have kz : k z = ⟨s, hs⟩ := by
    apply W.ι.isOpenEmbedding.injective
    rw [← comp_apply, kj, jz]
    rfl
  let a := Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[A] B)))
  let b := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := A) (A := R) (B := B)).toRingHom)
  have changeBase : IsPullback b a (Spec.map g.appTop) u :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A R B).flip
  have chart : IsPullback (pullback f ι).isoSpec.inv (Spec.map g.appTop) g T.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨(isoSpec_inv_naturality g).symm⟩
  have total := changeBase.paste_horiz (chart.paste_horiz (IsPullback.of_hasPullback f ι))
  have full : IsPullback (b ≫ (pullback f ι).isoSpec.inv ≫ pullback.fst f ι) a f (k ≫ W.ι) := by
    rw [kj]
    exact total
  have restricted := IsPullback.of_right' full (isPullback_morphismRestrict f W).flip
  have flat : Flat a := MorphismProperty.of_isPullback (P := @Flat) restricted inferInstance
  rw [← kz, ← finrank_of_isPullback _ _ _ _ restricted z]
  exact rank_of_local_tensor A B p flat

end AlgebraicGeometry.Scheme.Hom
