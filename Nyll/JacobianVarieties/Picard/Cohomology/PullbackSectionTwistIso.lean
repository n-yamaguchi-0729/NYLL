/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle

/-! # Pullback of twists along a section -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem nonempty_pullback_sectionTwist_iso_of_range_subset
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (hεU : Set.range ε.val ⊆ (U : Set C))
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (sectionTwist c ε t r) ≅
      sectionTwist c ε t' r) :=
  (sectionPowerComparisonOfInvertible c ε t (baseChangeSnd c ψ)
    (isInvertible_sectionIdeal_of_range_subset c ε U hεU t)
    (isInvertible_sectionIdeal_of_range_subset c ε U hεU t')
    (sectionIdeal_comap c ε ψ) r).2

end AlgebraicGeometry.RelPicard
