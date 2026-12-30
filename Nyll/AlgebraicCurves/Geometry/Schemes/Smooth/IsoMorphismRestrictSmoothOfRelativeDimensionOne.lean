/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

/-!
# Smoothness on the complement of a closed component

Factor the open inclusion through the other component by reducedness.
The lift is an open immersion and a section after base change.
-/

@[expose] public section

universe u

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry

theorem
 isIso_morphismRestrict_and_smoothOfRelativeDimension_one_of_coe_eq_compl_range_of_isClosedImmersion
    {k : Type u} [Field k]
    {X C₁ C₂ : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (hXred : IsReduced X)
    (c₁ : C₁ ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c₁]
    (i₁ : SchemeHomOver c₁ x) (i₂ : C₂ ⟶ X) [IsClosedImmersion i₁.val] [IsClosedImmersion i₂]
    (hjs : ∀ z : X, z ∈ Set.range i₁.val.base ∨ z ∈ Set.range i₂.base)
    (U : X.Opens) (hU : (U : Set X) = (Set.range i₂.base)ᶜ) :
    IsIso (i₁.val ∣_ U) ∧ SmoothOfRelativeDimension 1 (U.ι ≫ x) := by
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have inside : Set.range U.ι ⊆ Set.range i₁.val := by
    rw [Scheme.Opens.range_ι, hU]
    exact fun z hz => (hjs z).resolve_right hz
  let j := IsClosedImmersion.liftOfReduced i₁.val U.ι inside
  have hj : j ≫ i₁.val = U.ι := IsClosedImmersion.liftOfReduced_fac _ _ inside
  have square := isPullback_morphismRestrict i₁.val U
  have w : 𝟙 U.toScheme ≫ U.ι = j ≫ i₁.val := (Category.id_comp _).trans hj.symm
  have : IsSplitEpi (i₁.val ∣_ U) :=
    IsSplitEpi.mk' ⟨square.lift _ _ w, square.lift_fst _ _ w⟩
  have iso : IsIso (i₁.val ∣_ U) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (square.lift _ _ w) :=
    by
      have : IsIso (square.lift _ _ w ≫ (i₁.val ∣_ U)) := by
        rw [square.lift_fst]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (i₁.val ∣_ U)
  have : IsOpenImmersion j := by
    rw [← square.lift_snd _ _ w]
    infer_instance
  refine ⟨iso, ?_⟩
  · rw [← hj, Category.assoc, i₁.property]
    have : SmoothOfRelativeDimension (0 + 1) (j ≫ c₁) := inferInstance
    exact this

end AlgebraicGeometry
