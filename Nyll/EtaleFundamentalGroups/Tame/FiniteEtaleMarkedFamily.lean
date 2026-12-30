/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic

/-! # Pulling back the boundary along a finite étale cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace EtaleFundamentalGroups.Tame

universe u

/-- A finite étale cover of a smooth proper relative curve is smooth and
proper over the base. The preimage of its finite étale boundary is a
finite étale boundary whose complement is the pullback of the given open. -/
theorem finiteEtale_pullback_of_boundary_pair
    {B X Y D U : Scheme.{u}}
    (f : X ⟶ B) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (d : D ⟶ X) [IsClosedImmersion d] [IsFiniteEtale (d ≫ f)]
    (j : U ⟶ X) [IsOpenImmersion j] (hj : Set.range j = (Set.range d)ᶜ)
    (a : Y ⟶ X) [IsFiniteEtale a] :
    IsProper (a ≫ f) ∧ SmoothOfRelativeDimension 1 (a ≫ f) ∧
      IsClosedImmersion (pullback.snd d a) ∧
      IsFiniteEtale (pullback.snd d a ≫ a ≫ f) ∧
      IsOpenImmersion (pullback.snd j a) ∧
      Set.range (pullback.snd j a) = (Set.range (pullback.snd d a))ᶜ := by
  refine ⟨inferInstance, inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (a ≫ f)),
    inferInstance, ?_, inferInstance, ?_⟩
  · rw [← pullback.condition_assoc]
    have ha : IsFiniteEtale (pullback.fst d a) :=
      MorphismProperty.of_isPullback (P := @IsFiniteEtale)
        (IsPullback.of_hasPullback d a).flip ‹IsFiniteEtale a›
    exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFiniteEtale)
      (pullback.fst d a) (d ≫ f) ha ‹IsFiniteEtale (d ≫ f)›
  · rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd, hj]
    rfl

end EtaleFundamentalGroups.Tame
