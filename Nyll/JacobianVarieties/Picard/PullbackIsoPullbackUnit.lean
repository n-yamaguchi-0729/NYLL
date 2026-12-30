/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalencePullbackIsoTensorUnit
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.FinrankH1SectionsOfUnitEqZeroFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0SectionsOfBaseChangeEqSubsingletonH1Iff

/-! Descent of algebraic equivalence to the unit. -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard

open AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

/-- Compare both sides of the Euler criterion on a single extended cover. -/
theorem IsAlgEquivZero.descendField {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension 1 y]
    (V : Y.TwoAffineOpenCover) {N : Y.Modules} (line : Scheme.Modules.IsInvertible N)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (h : IsAlgEquivZero (pullback.snd y (Scheme.TwoAffineOpenCover.specMap k K))
      ((Scheme.Modules.pullback (pullback.fst y (Scheme.TwoAffineOpenCover.specMap k K))).obj N)) :
    IsAlgEquivZero y N := by
  let a := Scheme.TwoAffineOpenCover.specMap k K
  let f := pullback.fst y a
  let z := pullback.snd y a
  let W := V.pullback y K
  have : IsIntegral (Limits.pullback y a) :=
    pullback_of_geometrically (geometricallyIntegral_of_isAlgClosed y).geometrically_isIntegral K a
  have : SmoothOfRelativeDimension 1 z := SmoothOfRelativeDimension.pullback_snd 1 y a
  have extend (L : Y.Modules) (hl : Scheme.Modules.IsInvertible L) :
      (Module.finrank K (W.sectionsOf z ((Scheme.Modules.pullback f).obj L)).H0 : ℤ) -
        Module.finrank K (W.sectionsOf z ((Scheme.Modules.pullback f).obj L)).H1 =
      (Module.finrank k (V.sectionsOf y L).H0 : ℤ) - Module.finrank k (V.sectionsOf y L).H1 := by
    obtain ⟨⟨p⟩, ⟨q⟩⟩ := Scheme.TwoAffineOpenCover.nonempty_sectionsOf_cohomologyBaseChange
      y V L hl.exists_trivialization K
    exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n)
      (p.finrank_eq.symm.trans Module.finrank_baseChange)
      (q.finrank_eq.symm.trans Module.finrank_baseChange)
  apply (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k y N line V).mpr
  exact (extend N line).symm.trans
    (((isAlgEquivZero_iff_eulerChar_sectionsOf_eq K z _ (line.pullback f) W).mp h).trans
      ((Scheme.TwoAffineOpenCover.eulerChar_sectionsOf_congr z W
        (Scheme.Modules.pullbackUnitIso f).symm).trans
          (extend _ (Scheme.Modules.IsInvertible.unit Y))))

theorem nonempty_pullback_iso_pullback_unit_of_isAlgEquivZero_baseChange_of_curveModel_ratFunc
    (k : Type u) [Field k] [IsAlgClosed k] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (M : CurveModel k (RatFunc k)) (𝒲M : M.C.TwoAffineOpenCover) (i : M.C ⟶ X) (hi : i ≫ x =
      M.toBase)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hΩ : IsAlgEquivZero (pullback.snd x (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      ((Scheme.Modules.pullback (pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap k
        Ω))))).obj L)) :
    Nonempty ((Scheme.Modules.pullback i).obj L ≅
      (Scheme.Modules.pullback i).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  let a := Scheme.TwoAffineOpenCover.specMap k Ω
  let g := pullback.fst M.toBase a
  let z := pullback.snd M.toBase a
  let j : pullback M.toBase a ⟶ pullback x a :=
    pullback.lift (g ≫ i) z (by rw [Category.assoc, hi]; exact pullback.condition)
  have eq := hΩ.pullback j (show j ≫ pullback.snd x a = z from pullback.lift_snd _ _ _)
  have descended := IsAlgEquivZero.descendField M.toBase 𝒲M (hL.pullback i) Ω
    (eq.of_iso (Stacks.Cech.pullbackSquareIso i (pullback.fst x a) g j
      (pullback.lift_fst _ _ _) L))
  have genusZero :=
    (CurveModel.finrank_H1_sectionsOf_unit_eq_zero_and_finrank_H0_eq_one_of_ratFunc k M 𝒲M).1
  exact (IsAlgEquivZero.trivialOfGenusZero M.toBase 𝒲M genusZero (hL.pullback i) descended).map
    (fun e => e ≪≫ (Scheme.Modules.pullbackUnitIso i).symm)

end AlgebraicGeometry.RelPicard
