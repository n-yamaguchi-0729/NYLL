/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalencePullbackIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

/-! # Euler characteristic of a trivialized pullback in genus zero -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard

open AlgebraicCurve

namespace AlgebraicGeometry.RelPicard.IsAlgEquivZero

theorem nonempty_pullback_iso_pullback_unit_and_eulerChar_eq_one_of_curveModel_ratFunc
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (h0 : IsAlgEquivZero x L)
    (M : CurveModel k (RatFunc k)) (i : M.C ⟶ X) (hi : i ≫ x = M.toBase)
    (𝒲₀ : M.C.TwoAffineOpenCover)
    (h10 : ∀ 𝒲 : M.C.TwoAffineOpenCover,
      Module.finrank k (𝒲.sectionsOf M.toBase (SheafOfModules.unit M.C.ringCatSheaf :
        M.C.Modules)).H1 = 0 ∧
      Module.finrank k (𝒲.sectionsOf M.toBase (SheafOfModules.unit M.C.ringCatSheaf :
        M.C.Modules)).H0 = 1) :
    Nonempty ((Scheme.Modules.pullback i).obj L ≅ (Scheme.Modules.pullback i).obj
      (SheafOfModules.unit X.ringCatSheaf)) ∧
    ∀ 𝒲' : M.C.TwoAffineOpenCover,
      (Module.finrank k ↥(𝒲'.sectionsOf M.toBase ((Scheme.Modules.pullback i).obj L)).H0 : ℤ) -
        Module.finrank k (𝒲'.sectionsOf M.toBase ((Scheme.Modules.pullback i).obj L)).H1 = 1 := by
  have equiv := h0.pullback i hi
  have line := hL.pullback i
  refine ⟨(trivialOfGenusZero M.toBase 𝒲₀ (h10 𝒲₀).1 line equiv).map
    (fun e => e ≪≫ (Scheme.Modules.pullbackUnitIso i).symm), fun V => ?_⟩
  erw [(isAlgEquivZero_iff_eulerChar_sectionsOf_eq k M.toBase _ line V).mp equiv,
    (h10 V).1, (h10 V).2, Nat.cast_zero, Nat.cast_one, sub_zero]

end AlgebraicGeometry.RelPicard.IsAlgEquivZero
