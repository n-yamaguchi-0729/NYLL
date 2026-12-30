/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.NeronModels.Basic

/-!
# Uniqueness of Néron models

The Néron mapping property extends maps on generic fibres. Functoriality of restriction
ensures that extensions of inverse maps compose to identities.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

section

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable {X X' : Scheme.{u}}

private theorem comp_eq_id_of_genericFibre
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (mapping : NeronUniqueExtension R K f) (smooth : Smooth f)
    (u : SchemeHomOver f f') (v : SchemeHomOver f' f)
    (inverseOnFibre : (genericFibreRestrict R K f' f u).val ≫
      (genericFibreRestrict R K f f' v).val = 𝟙 _) :
    u.val ≫ v.val = 𝟙 X := by
  have fibreComposition :
      genericFibreRestrict R K f f (schemeHomOverComp u v) =
        genericFibreRestrict R K f f (schemeHomOverId f) := by
    rw [genericFibreRestrict_schemeHomOverComp, genericFibreRestrict_schemeHomOverId]
    exact Subtype.ext inverseOnFibre
  have inj : Function.Injective (genericFibreRestrict R K f f) := (mapping X f smooth).1
  have eq := inj fibreComposition
  exact congrArg Subtype.val eq

theorem neronTwoModels_isoExtension_isIso
    {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}
    (hNf : NeronUniqueExtension R K f) (hNf' : NeronUniqueExtension R K f')
    (hsf : Smooth f) (hsf' : Smooth f')
    {uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))}
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.val ≫ vK.val = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.val ≫ uK.val = 𝟙 (pullback f' (specGenericFibreInclusion R K)))
    {u : SchemeHomOver f f'} (hu : genericFibreRestrict R K f' f u = uK) :
    IsIso u.val := by
  obtain ⟨v, hv⟩ := (hNf X' f' hsf').2 vK
  change genericFibreRestrict R K f f' v = vK at hv
  refine ⟨⟨v.val, ?_, ?_⟩⟩
  · apply comp_eq_id_of_genericFibre hNf hsf u v
    rw [hu, hv]
    exact huv
  · apply comp_eq_id_of_genericFibre hNf' hsf' v u
    rw [hv, hu]
    exact hvu

end

section BundleForm

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {X X' : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R)}

theorem NeronModelPropertyBundle.exists_isoExtension
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.val ≫ vK.val = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.val ≫ uK.val = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃ (u : SchemeHomOver f f') (v : SchemeHomOver f' f),
      genericFibreRestrict R K f' f u = uK ∧
      genericFibreRestrict R K f f' v = vK ∧
      u.val ≫ v.val = 𝟙 X ∧ v.val ≫ u.val = 𝟙 X' := by
  obtain ⟨u, hu⟩ := (h'.neronMapping X f h.smooth).2 uK
  obtain ⟨v, hv⟩ := (h.neronMapping X' f' h'.smooth).2 vK
  change genericFibreRestrict R K f' f u = uK at hu
  change genericFibreRestrict R K f f' v = vK at hv
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · apply comp_eq_id_of_genericFibre h.neronMapping h.smooth u v
    rw [hu, hv]
    exact huv
  · apply comp_eq_id_of_genericFibre h'.neronMapping h'.smooth v u
    rw [hv, hu]
    exact hvu

theorem NeronModelPropertyBundle.existsUnique_isoExtension
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    (uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K)))
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.val ≫ vK.val = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.val ≫ uK.val = 𝟙 (pullback f' (specGenericFibreInclusion R K))) :
    ∃! u : SchemeHomOver f f',
      genericFibreRestrict R K f' f u = uK ∧
      ∃ v : SchemeHomOver f' f,
        genericFibreRestrict R K f f' v = vK ∧
        u.val ≫ v.val = 𝟙 X ∧ v.val ≫ u.val = 𝟙 X' := by
  obtain ⟨u, v, hu, hv, huvId, hvuId⟩ := h.exists_isoExtension h' uK vK huv hvu
  refine ⟨u, ⟨hu, v, hv, huvId, hvuId⟩, ?_⟩
  rintro candidate ⟨hcandidate, -⟩
  exact (h'.neronMapping X f h.smooth).1 (hcandidate.trans hu.symm)

theorem NeronModelPropertyBundle.isoExtension_isIso
    (h : NeronModelPropertyBundle R K f) (h' : NeronModelPropertyBundle R K f')
    {uK : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f' (specGenericFibreInclusion R K))}
    (vK : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (huv : uK.val ≫ vK.val = 𝟙 (pullback f (specGenericFibreInclusion R K)))
    (hvu : vK.val ≫ uK.val = 𝟙 (pullback f' (specGenericFibreInclusion R K)))
    {u : SchemeHomOver f f'} (hu : genericFibreRestrict R K f' f u = uK) :
    IsIso u.val :=
  neronTwoModels_isoExtension_isIso h.neronMapping h'.neronMapping h.smooth h'.smooth
    vK huv hvu hu

end BundleForm

end NeronModelInfra
