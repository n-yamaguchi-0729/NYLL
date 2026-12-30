/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.FiniteIdealOpenExtension
public import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv

/-! # Equations of a schematic closure over a trait -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem saturatedByUnit {Y X : Scheme.{u}} (h : Y ⟶ X) [QuasiCompact h]
    (a : Γ(X, ⊤)) (unit : IsUnit (h.appTop a)) (U : X.affineOpens) (s : Γ(X, U))
    (zero : X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op a * s ∈ h.ker.ideal U) :
    s ∈ h.ker.ideal U := by
  let i := homOfLE (le_top : U.val ≤ ⊤)
  rw [Hom.ker_apply, RingHom.mem_ker, map_mul] at zero
  rw [Hom.ker_apply, RingHom.mem_ker]
  have nat := ConcreteCategory.congr_hom (h.naturality i.op) a
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at nat
  have restricted : IsUnit (h.app U (X.presheaf.map i.op a)) := by
    rw [nat]
    exact unit.map _
  exact restricted.mul_right_eq_zero.mp zero

theorem comap_ker_subschemeIota_comp_mapOnProdOver_eq_and_saturated_of_isDiscreteValuationRing
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S}
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : Spec (CommRingCat.of O)
      ⟶ S)
    (T' : Type u) [Field T'] [Algebra O T'] [IsFractionRing O T']
    {gT : Spec (CommRingCat.of T') ⟶ S} (hψ : Spec.map (CommRingCat.ofHom (algebraMap O T')) ≫ g =
      gT)
    (I : (pullback f gT).IdealSheafData) :
    ((I.subschemeι ≫ mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ).ker).comap
        (mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T'))) hψ) = I ∧
      ∀ (ϖ : O), Irreducible ϖ → ∀ (U : (pullback f g).affineOpens) (s : Γ(pullback f g, U)),
        (pullback f g).presheaf.map (homOfLE (le_top : (U : (pullback f g).Opens) ≤ ⊤)).op
            ((pullback.snd f g).appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) * s ∈
            (I.subschemeι ≫ mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T')))
              hψ).ker.ideal U →
          s ∈ (I.subschemeι ≫ mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap O T')))
            hψ).ker.ideal U := by
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap O T'))
  let j := mapOnProdOver f ψ hψ
  let q := pullback.snd f g
  let r := pullback.snd f gT
  have square : IsPullback j r q ψ := isPullback_mapOnProdOver f ψ hψ
  have : IsOpenImmersion ψ := Scheme.isOpenImmersion_SpecMap_fractionField_of_dvr O T'
  have : IsOpenImmersion j := MorphismProperty.of_isPullback square.flip inferInstance
  have : QuasiCompact j := MorphismProperty.of_isPullback square.flip inferInstance
  refine ⟨I.comap_map_of_isOpenImmersion j, fun a prime =>
    saturatedByUnit (I.subschemeι ≫ j) (q.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) ?_⟩
  have through : (I.subschemeι ≫ j) ≫ q = (I.subschemeι ≫ r) ≫ ψ := by
    rw [Category.assoc, square.w, Category.assoc]
  have unit : IsUnit (algebraMap O T' a) :=
    IsUnit.mk0 _ (fun h => prime.ne_zero (IsFractionRing.injective O T' (h.trans
      (map_zero _).symm)))
  have transport : (Scheme.ΓSpecIso (.of O)).inv ≫ q.appTop ≫ (I.subschemeι ≫ j).appTop =
      CommRingCat.ofHom (algebraMap O T') ≫ (Scheme.ΓSpecIso (.of T')).inv ≫
        (I.subschemeι ≫ r).appTop := by
    rw [← Hom.comp_appTop, through, Hom.comp_appTop (I.subschemeι ≫ r) ψ, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change IsUnit (((Scheme.ΓSpecIso (.of O)).inv ≫ q.appTop ≫ (I.subschemeι ≫ j).appTop) a)
  rw [transport]
  exact (unit.map (Scheme.ΓSpecIso (.of T')).inv.hom).map (I.subschemeι ≫ r).appTop.hom

end AlgebraicGeometry.Scheme.IdealSheafData
