/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Faithfully flat pullback reflects containment of relative divisors -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Reflection of ideal containment works even when the degrees differ. -/
theorem pullbackAlong_I_le_iff {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r s : ℕ}
    {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) [Flat φ] [Surjective φ]
    (D : RelEffCartierDiv f r g') (E : RelEffCartierDiv f s g') :
    (D.pullbackAlong φ hφ).I ≤ (E.pullbackAlong φ hφ).I ↔ D.I ≤ E.I := by
  let π := mapOnProdOver f φ hφ
  have square := (isPullback_mapOnProdOver f φ hφ).flip
  have : Flat π := MorphismProperty.of_isPullback square (inferInstance : Flat φ)
  have : Surjective π := MorphismProperty.of_isPullback square (inferInstance : Surjective φ)
  exact Scheme.IdealSheafData.comap_le_comap_iff_of_flat_surjective π D.I E.I

theorem pullbackAlong_injective
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) [Flat φ] [Surjective φ] :
    Function.Injective fun D : RelEffCartierDiv f r g' => D.pullbackAlong φ hφ := by
  intro D E eq
  have same := congrArg RelEffCartierDiv.I eq
  exact RelEffCartierDiv.ext (le_antisymm
    ((pullbackAlong_I_le_iff φ hφ D E).mp same.le)
    ((pullbackAlong_I_le_iff φ hφ E D).mp same.ge))

end AlgebraicGeometry.RelEffCartierDiv
