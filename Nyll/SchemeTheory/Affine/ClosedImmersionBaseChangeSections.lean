/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
import Nyll.SchemeTheory.Morphisms.OpenImmersionQuotient

/-! # Section rings after base change along a closed immersion -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

/-- The restriction of a pullback along a nilpotent closed immersion to an affine
open is given by the spectrum of the quotient by the extended kernel. -/
theorem IsPullback.exists_iso_Spec_quotient_comp_morphismRestrict_eq
    {T' T : Type u} [CommRing T'] [CommRing T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π))
    {P P₀ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of T')) (p₀ : P₀ ⟶ Spec (CommRingCat.of T))
    (G : P₀ ⟶ P) (hG : IsPullback G p₀ p (Spec.map (CommRingCat.ofHom π)))
    (D : P.Opens) (hD : IsAffineOpen D) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom p D
    IsNilpotent ((RingHom.ker π).map (algebraMap T' Γ(P, D))) ∧
    ∃ ε : Spec (CommRingCat.of (Γ(P, D) ⧸ (RingHom.ker π).map (algebraMap T' Γ(P, D)))) ≅
        ↑(G ⁻¹ᵁ D),
      ε.hom ≫ G ∣_ D ≫ hD.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          ((RingHom.ker π).map (algebraMap T' Γ(P, D))))) := by
  intro inst
  let φ := algebraMap T' Γ(P, D)
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := hker
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl
  · have hφ : CommRingCat.ofHom φ =
        (Scheme.ΓSpecIso (.of T')).inv ≫ p.appLE ⊤ D le_top := rfl
    have hDp : hD.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) = (D.ι ≫ p) ≫ 𝟙 _ := by
      rw [Category.comp_id, hφ, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
        ← IsAffineOpen.fromSpec_top,
        IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hD le_top,
        IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec_assoc]
    have hrestrict := (isPullback_morphismRestrict G D).paste_vert hG
    have hchart : IsPullback hD.isoSpec.hom (D.ι ≫ p) (Spec.map (CommRingCat.ofHom φ)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hDp⟩
    have hactual := hrestrict.paste_horiz hchart
    rw [Category.comp_id] at hactual
    have hquot := isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_quotientMap_of_surjective π hπ φ)
    exact ⟨hquot.isoIsPullback _ _ hactual, by
      rw [← Category.assoc]
      exact hquot.isoIsPullback_hom_fst _ _ hactual⟩

end AlgebraicGeometry
