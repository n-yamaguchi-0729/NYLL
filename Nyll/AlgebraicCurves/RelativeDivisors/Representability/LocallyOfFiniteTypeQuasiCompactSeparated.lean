/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalSumMap
public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyWidePullbackBase
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalProper

/-! # Finiteness and separation for universal divisors supported on an open -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem locallyOfFiniteType_quasiCompact_isSeparated_of_universal_supportedIn
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [IsLocallyNoetherian S] (U : 𝒞.Opens)
    [SmoothOfRelativeDimension 1 (U.ι ≫ f)] [QuasiCompact (U.ι ≫ f)] (r : ℕ)
    {Y : Scheme.{u}} (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y) (hDunivU : Duniv.SupportedIn U)
    (huniv : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (D : RelEffCartierDiv f r g), D.SupportedIn U →
      ∃! φ : {φ : T ⟶ Y // φ ≫ y = g}, PullsBackOver Duniv φ.val φ.property D) :
    LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y := by
  have universal := (supportedFamilyEquiv_isUniversal_iff (f := f) (r := r) (U := U) (y := y)
    ⟨Duniv, hDunivU⟩).mpr huniv
  exact universal.finiteTypeSeparated

end AlgebraicGeometry.RelEffCartierDiv
