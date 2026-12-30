/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso

/-! # Pullback of powers of a section ideal on the smooth locus -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

theorem nonempty_pullback_sectionIdeal_pow_module_iso_of_smoothLocus
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (r : ℕ) :
    Nonempty
      ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (((sectionIdeal c ε t) ^ r).module) ≅
      ((sectionIdeal c ε t') ^ r).module) := by
  exact (sectionPowerComparisonOfInvertible c ε t (baseChangeSnd c ψ)
    (isInvertible_sectionIdeal_of_range_subset c ε U hεU t)
    (isInvertible_sectionIdeal_of_range_subset c ε U hεU t')
    (sectionIdeal_comap c ε ψ) r).1

end AlgebraicGeometry.RelPicard
