/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint
public import Nyll.SchemeTheory.CategoryTheory.Pullback

/-! # A point disjoint from a component -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

open RelPicard

theorem comap_curveChange_ofPoint_eq_top_and_isIso_pullbackModuleComparison_of_disjoint
    {R : Type u} [CommRing R] {C C'' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R)) (c'' : C'' ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (i'' : C'' ⟶ C) (hi'' : i'' ≫ c = c'') [IsClosedImmersion i'']
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (Q : T ⟶ C) (hQ : Q ≫ c = t)
    (hdisj : Disjoint (Set.range Q.base) (Set.range i''.base))
    (V : C.Opens) (hQV : Set.range Q.base ⊆ (V : Set C)) [SmoothOfRelativeDimension 1 (V.ι ≫ c)] :
    (RelEffCartierDiv.ofPoint c Q hQ).I.comap (RelPicard.curveChange i'' hi'' t) = ⊤ ∧
      IsIso (Stacks.Divisors.pullbackIdealSheafComapMap (RelPicard.curveChange
        i'' hi'' t)
               (RelEffCartierDiv.ofPoint c Q hQ).I) := by
  let a := curveChange i'' hi'' t
  let D := ofPoint c Q hQ
  have projection : a ≫ pullback.fst c t = pullback.fst c'' t ≫ i'' :=
    (IsPullback.fst_pullbackMap_of_comp_eq c c'' t i'' hi'').flip.w
  have unit : D.I.comap a = ⊤ := by
    apply (D.I.comap a).support_eq_bot_iff.mp
    apply bot_unique
    intro y hy
    rw [Scheme.IdealSheafData.support_comap] at hy
    have hit : pullback.fst c t (a y) ∈ Set.range Q :=
      (image_support_ofPoint Q hQ).le ⟨a y, hy, rfl⟩
    rw [← Scheme.Hom.comp_apply, projection, Scheme.Hom.comp_apply] at hit
    exact (Set.disjoint_left.mp hdisj hit (Set.mem_range_self _)).elim
  have inv := D.isInvertible_I_of_supportedIn V
    (supportedIn_ofPoint Q hQ V fun b => hQV ⟨b, rfl⟩)
  refine ⟨unit, Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison a inv ?_⟩
  rw [unit]
  exact Scheme.IdealSheafData.isInvertible_top

end AlgebraicGeometry.RelEffCartierDiv
