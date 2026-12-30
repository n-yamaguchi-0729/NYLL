/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetPullHomotopy

/-!
# The quotient category is fibered over the index

Cartesian arrows descend to the homotopy category. For uniqueness,
factor homotopic arrows over the given index map, then lift their
homotopy using the termwise pullback property.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy.RelativeSystemHR

open RelativeSystem

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}
  {U W : RelativeSystem D} {i : I} (r : i ⟶ U.index) (g : W.index ⟶ i)

/-- Equality of homotopy classes implies equality of index maps. -/
theorem index_eq {a b : W ⟶ U} (h : (quotient D).map a = (quotient D).map b) :
    a.index = b.index :=
  congrArg (projection D).map h

/-- The factorization of arrows over the chosen index map respects homotopy classes. -/
theorem factor_eq {a b : W ⟶ U} (h : (quotient D).map a = (quotient D).map b) :
    ∀ (ea : g ≫ r = a.index) (eb : g ≫ r = b.index),
      (quotient D).map (factor r g a ea) = (quotient D).map (factor r g b eb) := by
  rw [quotient_map_eq_iff] at h
  induction h with
  | rel a b h =>
    intro ea eb
    apply CategoryTheory.Quotient.sound
    refine ⟨pullHomotopy r ?_ rfl⟩
    rw [factor_comp, factor_comp]
    exact h.some
  | refl a => exact fun _ _ => rfl
  | symm a b _ ih => exact fun eb ea => (ih ea eb).symm
  | trans a b c hab _ ihab ihbc =>
    intro ea ec
    have eb : g ≫ r = b.index := ea.trans (index_eq ((quotient_map_eq_iff a b).mpr hab))
    exact (ihab ea eb).trans (ihbc eb ec)

/-- Cancellation of a Cartesian projection among morphisms over the same
arrow, after passage to homotopy classes. -/
theorem pullMap_cancel {a b : W ⟶ U.pull r} (hi : a.index = b.index)
    (h : (quotient D).map a ≫ (quotient D).map (U.pullMap r) =
      (quotient D).map b ≫ (quotient D).map (U.pullMap r)) :
    (quotient D).map a = (quotient D).map b := by
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  have ha : a.index ≫ r = (a ≫ U.pullMap r).index := rfl
  have hb : a.index ≫ r = (b ≫ U.pullMap r).index := congrArg (· ≫ r) hi
  have e := factor_eq r a.index h ha hb
  have e₁ : factor r a.index (a ≫ U.pullMap r) ha = a :=
    pullMap_ext r rfl (factor_comp _ _ _ _)
  have e₂ : factor r a.index (b ≫ U.pullMap r) hb = b :=
    pullMap_ext r hi (factor_comp _ _ _ _)
  rw [e₁, e₂] at e
  exact e

/-- The strict Cartesian lift remains strongly Cartesian after quotienting. -/
theorem isStronglyCartesian_pullMap :
    (projection D).IsStronglyCartesian r ((quotient D).map (U.pullMap r)) where
  toIsHomLift := IsHomLift.map (projection D) ((quotient D).map (U.pullMap r))
  universal_property' {Z} g a ha := by
    obtain ⟨b, rfl⟩ := (quotient D).map_surjective (X := Z.as) (Y := U) a
    have h : g ≫ r = b.index :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) Z ((quotient D).obj U) (g ≫ r)
        ((quotient D).map b) ha
    let l := factor r g b h
    have hl : (quotient D).map l ≫ (quotient D).map (U.pullMap r) = (quotient D).map b :=
      ((quotient D).map_comp l (U.pullMap r)).symm.trans
        (congrArg (quotient D).map (factor_comp r g b h))
    refine ⟨(quotient D).map l, ⟨IsHomLift.map (projection D) ((quotient D).map l), hl⟩, ?_⟩
    rintro c ⟨hc, e⟩
    obtain ⟨d, rfl⟩ := (quotient D).map_surjective (X := Z.as) (Y := U.pull r) c
    have h' : g = d.index :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) Z ((quotient D).obj (U.pull r))
        g ((quotient D).map d) hc
    exact pullMap_cancel r h'.symm (e.trans hl.symm)

/-- The homotopy category over a target diagram is itself fibered over the index. -/
instance (D : I ⥤ SpecialHypercover (x ≫ f)) : (projection D).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun U _ r =>
    ⟨(quotient D).obj (U.as.pull r), (quotient D).map (U.as.pullMap r),
      isStronglyCartesian_pullMap (U := U.as) r⟩

end EtaleHomotopy.RelativeSystemHR
