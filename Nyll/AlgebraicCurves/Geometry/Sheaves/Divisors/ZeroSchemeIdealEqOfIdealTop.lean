/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan

/-! # The zero scheme of a unit ideal -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.zeroIdeal_global_frame {X : Scheme.{u}} {M : X.Modules}
    (line : IsInvertible M) {v : Γ(M, ⊤)} (basis : IsFrameOn v ⊤)
    (s : 𝟙_ X.Modules ⟶ M) (c : Γ(X, ⊤))
    (eqn : s.app ⊤ (toUnitSection ⊤ 1) = c • v) :
    zeroSchemeIdeal s = IdealSheafData.ofIdealTop (Ideal.span {c}) := by
  apply IdealSheafData.ext
  funext U
  rw [line.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul v basis s c eqn U le_top,
    IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

theorem zeroSchemeIdeal_eq_ofIdealTop_of_app_eq_smul
    {X : Scheme.{u}} (t : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (r : Γ(X, ⊤))
    (ht : t.app ⊤ (toUnitSection ⊤ 1) = r • toUnitSection ⊤ 1) :
    zeroSchemeIdeal t = IdealSheafData.ofIdealTop (Ideal.span {r}) :=
  (IsInvertible.unit X).zeroIdeal_global_frame (isFrameOn_unitSection (U := ⊤) ⊤) t r ht

end AlgebraicGeometry.Scheme.Modules
