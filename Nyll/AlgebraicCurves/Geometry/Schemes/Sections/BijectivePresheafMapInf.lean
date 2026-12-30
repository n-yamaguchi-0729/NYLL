/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.Affine.UniqueExtensionToAffine

/-! # Hartogs restriction on an arbitrary open subscheme -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

theorem bijective_presheaf_map_inf_of_isIntegrallyClosed_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (V U : X.Opens)
    (hV : ∀ x : X, x ∈ V → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (hU : ∀ x : X, x ∈ V → ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  let E (x : V.toScheme) := (V.stalkIso x).commRingCatIsoToRingEquiv
  have normal (x : V.toScheme) :
      IsDomain (V.toScheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (V.toScheme.presheaf.stalk x) := by
    obtain ⟨domain, integral⟩ := hV x.val x.property
    have dom := MulEquiv.isDomain (X.presheaf.stalk x.val) (E x).toMulEquiv
    exact ⟨dom, IsIntegrallyClosed.of_equiv (E x).symm⟩
  let W := V.ι ⁻¹ᵁ U
  have covers (x : V.toScheme) (h : ringKrullDim (V.toScheme.presheaf.stalk x) ≤ 1) :
      x ∈ W :=
    hU x.val x.property ((ringKrullDim_eq_of_ringEquiv (E x)).ge.trans h)
  have res := Opens.bijective_appTop_of_isIntegrallyClosed_stalk normal W covers
  rw [Opens.ι_appTop] at res
  have images : ∃ i : V.ι ''ᵁ (W.ι ''ᵁ ⊤) ⟶ V.ι ''ᵁ ⊤,
      Function.Bijective (X.presheaf.map i.op) :=
    ⟨V.ι.opensFunctor.map (homOfLE le_top), res⟩
  rw [Opens.ι_image_top, Opens.ι_image_top] at images
  dsimp only [W] at images
  rw [Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι] at images
  obtain ⟨i, hi⟩ := images
  rwa [Subsingleton.elim (homOfLE (inf_le_left : V ⊓ U ≤ V)) i]

end AlgebraicGeometry.Scheme
