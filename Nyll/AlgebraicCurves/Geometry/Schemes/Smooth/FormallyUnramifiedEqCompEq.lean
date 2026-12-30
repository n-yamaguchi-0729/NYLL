/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.LocalSchemeSections

/-! # Uniqueness of local scheme sections of a formally unramified morphism -/

@[expose] public section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

/-- Morphisms from the spectrum of a local ring over a formally unramified morphism locally of
finite type are equal if they agree along a morphism whose image contains the closed point. -/
theorem FormallyUnramified.eq_of_comp_eq_of_isLocalRing
    {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    {O : Type u} [CommRing O] [IsLocalRing O]
    (a b : Spec (CommRingCat.of O) ⟶ X) (hf : a ≫ f = b ≫ f)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of O))
    (ht : IsLocalRing.closedPoint O ∈ Set.range t.base)
    (hab : t ≫ a = t ≫ b) : a = b := by
  let source : Over Y := Over.mk (a ≫ f)
  let target : Over Y := Over.mk f
  let a' : source ⟶ target := Over.homMk a
  let b' : source ⟶ target := Over.homMk b hf.symm
  let inclusion := (equalizer.ι a' b').left
  have diag :
      (prod.lift (𝟙 target) (𝟙 target)).left ≫ (Over.prodLeftIsoPullback target target).hom =
        pullback.diagonal target.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, ← Over.comp_left,
        prod.lift_fst, Over.id_left, pullback.diagonal_fst]
    · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_snd, ← Over.comp_left,
        prod.lift_snd, Over.id_left, pullback.diagonal_snd]
  have : IsOpenImmersion inclusion := by
    have : IsOpenImmersion
        ((prod.lift (𝟙 target) (𝟙 target)).left ≫
          (Over.prodLeftIsoPullback target target).hom) := by
      rw [diag]
      change IsOpenImmersion (pullback.diagonal f)
      infer_instance
    have openDiag :=
      IsOpenImmersion.of_comp (prod.lift (𝟙 target) (𝟙 target)).left
        (Over.prodLeftIsoPullback target target).hom
    exact MorphismProperty.of_isPullback
      (((isPullback_equalizer_prod a' b').map (Over.forget Y)).flip) openDiag
  let t' : Over.mk (t ≫ source.hom) ⟶ source := Over.homMk t
  have ht' : t' ≫ a' = t' ≫ b' := Over.OverMorphism.ext hab
  let factor := (equalizer.lift t' ht').left
  have hfactor : factor ≫ inclusion = t :=
    congrArg Over.Hom.left (equalizer.lift_ι t' ht')
  obtain ⟨x, hx⟩ := ht
  have hclosed : IsLocalRing.closedPoint O ∈ Set.range inclusion :=
    ⟨factor x, (congrArg (fun g : T ⟶ Spec (CommRingCat.of O) => g x) hfactor).trans hx⟩
  have hrange := range_subset_of_apply_closedPoint_mem (𝟙 (Spec (CommRingCat.of O)))
    inclusion.isOpenEmbedding.isOpen_range hclosed
  have hsection := IsOpenImmersion.lift_fac inclusion (𝟙 (Spec (CommRingCat.of O))) hrange
  have hequal : inclusion ≫ a = inclusion ≫ b :=
    congrArg Over.Hom.left (equalizer.condition a' b')
  have hcomp := congrArg (fun g => IsOpenImmersion.lift _ _ hrange ≫ g) hequal
  simpa only [← Category.assoc, hsection, Category.id_comp] using hcomp

end AlgebraicGeometry
