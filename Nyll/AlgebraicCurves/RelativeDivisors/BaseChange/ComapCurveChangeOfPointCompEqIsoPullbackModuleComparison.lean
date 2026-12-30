/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqIdMemOpens

/-! # Graph pullback on a smooth component -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open RelPicard


theorem
 comap_curveChange_ofPoint_comp_eq_and_isIso_pullbackModuleComparison_of_isIso_morphismRestrict
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
      [IsSeparated c']
    (i : C' ⟶ C) (hi : i ≫ c = c') [IsClosedImmersion i]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (P : T ⟶ C') (hP : P ≫ c' = t)
    (U : C.Opens) (hPU : Set.range (P ≫ i).base ⊆ (U : Set C)) [IsIso (i ∣_ U)]
    [SmoothOfRelativeDimension 1 (U.ι ≫ c)] :
    (RelEffCartierDiv.ofPoint c (P ≫ i)
      (by rw [Category.assoc, hi, hP])).I.comap (RelPicard.curveChange i hi t) =
        (RelEffCartierDiv.ofPoint c' P hP).I ∧
      IsIso (Stacks.Divisors.pullbackIdealSheafComapMap (RelPicard.curveChange i hi t)
               (RelEffCartierDiv.ofPoint c (P ≫ i)
        (by rw [Category.assoc, hi, hP])).I) := by
  let a := curveChange i hi t
  have square : IsPullback a (pullback.fst c' t) (pullback.fst c t) i :=
    (IsPullback.fst_pullbackMap_of_comp_eq c c' t i hi).flip
  have : Mono a := square.mono_fst_of_mono
  have over : (P ≫ i) ≫ c = t := by rw [Category.assoc, hi, hP]
  have graphs : IsPullback (graphOver c' P hP) (𝟙 T) a (graphOver c (P ≫ i) over) := by
    refine IsPullback.of_vert_isIso_mono ⟨?_⟩
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [graphOver_fst, Category.assoc, square.w, ← Category.assoc, graphOver_fst]
    · rw [graphOver_snd, Category.assoc, show a ≫ pullback.snd c t = _ from curveChange_snd i hi t,
        graphOver_snd]
  have ideal : (ofPoint c (P ≫ i) over).I.comap a = (ofPoint c' P hP).I := by
    rw [ofPoint_I, ofPoint_I]
    exact (Stacks.Hilbert.ker_of_isPullback graphs).symm
  have inv := isInvertible_I_of_supportedIn U _
    (supportedIn_ofPoint (P ≫ i) over U fun b => hPU ⟨b, rfl⟩)
  refine ⟨ideal, Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison a inv ?_⟩
  rw [ideal]
  have : SmoothOfRelativeDimension 1 ((i ⁻¹ᵁ U).ι ≫ c') := by
    rw [← hi, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    exact smoothOfRelativeDimension_comp (n := 0) (m := 1) (f := i ∣_ U) (g := U.ι ≫ c)
  exact isInvertible_I_of_supportedIn (i ⁻¹ᵁ U) _
    (supportedIn_ofPoint P hP (i ⁻¹ᵁ U) fun b => hPU ⟨b, rfl⟩)

end AlgebraicGeometry.RelEffCartierDiv
