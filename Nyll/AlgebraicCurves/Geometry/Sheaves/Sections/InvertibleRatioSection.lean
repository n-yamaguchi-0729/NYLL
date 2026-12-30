/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

/-! # Computing a quotient of sections in affine coordinates -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc

private theorem atOne {X : Scheme.{u}} {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    {U V : X.Opens} (h : U ≤ V) :
    M.presheaf.map (homOfLE h).op (s.app V (toUnitSection V 1)) = s.app U (toUnitSection U 1) := by
  have eq := ConcreteCategory.congr_hom
    (s.mapPresheaf.naturality (homOfLE h).op) (toUnitSection V 1)
  simpa only [mapPresheaf_app, Opposite.unop_op, ConcreteCategory.comp_apply, unit_map_one]
    using eq.symm

theorem IsInvertible.exists_ratio_section
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s t : 𝟙_ X.Modules ⟶ M) :
    ∃ r : Γ(X, (Scheme.Modules.zeroSchemeIdeal t).support.compl),
      ∀ (U : X.affineOpens) (hU : U.val ≤ (Scheme.Modules.zeroSchemeIdeal t).support.compl)
        (τ : M.restrict U.val.ι ≅ 𝟙_ (U.val : Scheme.{u}).Modules),
        (X.presheaf.map (homOfLE hU).op).hom r * Scheme.Modules.coeff t U.val τ.hom =
          Scheme.Modules.coeff s U.val τ.hom :=
  by
    let W := (zeroSchemeIdeal t).support.compl
    have gen := hM.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal t W
      (Set.disjoint_left.mpr fun _ a b => a b)
    obtain ⟨r, eq⟩ := (gen (W := W) le_top le_rfl).surjective (s.app W (toUnitSection W 1))
    change r • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (t.app ⊤ (toUnitSection ⊤ 1)) = _ at eq
    rw [atOne] at eq
    refine ⟨r, fun U h τ => ?_⟩
    have small := congrArg (M.presheaf.map (homOfLE h).op) eq
    rw [M.map_smul, atOne, atOne] at small
    have coordinate := congrArg (tX τ.hom (le_refl U.val)) small
    rw [tX_smul, tX_sApp, tX_sApp, ← coeff_eq_cX, ← coeff_eq_cX] at coordinate
    exact coordinate

end AlgebraicGeometry.Scheme.Modules
