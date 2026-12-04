/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameOpenPlaceIndices
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # A common auxiliary exponent for the actual tame boundary -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open scoped BigOperators

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original tame cover has an integer invertible on the relative base
and divisible by every ramification index in its actual compactification. -/
theorem exists_unit_commonMultiple_of_tame_openCover
    {K F E O : Type} [Field K] [IsAlgClosed K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [CommRing O] [IsLocalRing O]
    (c : K ≃+* IsLocalRing.ResidueField O) (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (W : FiniteEtale X) [IsConnected W]
    (hTame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hSurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k] (hSquare : k ≫ d = W.hom ≫ j)
    (hBoundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j) :
    ∃ n : ℕ+, IsUnit ((n : ℕ) : O) ∧ ∀ w : Place K E,
      Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hSurj) w ∣ (n : ℕ) := by
  classical
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let e (w : Place K E) := Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hSurj) w
  let B := N.openBoundaryPlaces_finite k
  let n := ∏ w ∈ B.toFinset, e w
  have hUnitK : IsUnit (n : K) := by
    change IsUnit (((∏ w ∈ B.toFinset, e w) : ℕ) : K)
    rw [Nat.cast_prod]
    exact IsUnit.prod_iff.mpr fun w _ ↦
      isUnit_ramificationIndexAlong_of_isTame M N j W hTame d hd hSurj k hSquare hBoundary w
  have hPos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hUnitK.ne_zero (by rw [h, Nat.cast_zero])
  have hUnitR : IsUnit (n : O) := by
    apply isUnit_of_map_unit (IsLocalRing.residue O)
    rw [map_natCast]
    simpa only [map_natCast] using hUnitK.map c.toRingHom
  refine ⟨⟨n, hPos⟩, hUnitR, fun w ↦ ?_⟩
  by_cases hw : w ∈ N.openBoundaryPlaces k
  · exact Finset.dvd_prod_of_mem e (B.mem_toFinset.mpr hw)
  · have : IsFiniteEtale W.hom := W.prop
    have : Etale (k ≫ d) := by rw [hSquare]; infer_instance
    change e w ∣ n
    rw [show e w = 1 from M.finiteCurveFieldMap_unramified_on_open N d hd hSurj k w hw]
    exact one_dvd n

end EtaleFundamentalGroups
