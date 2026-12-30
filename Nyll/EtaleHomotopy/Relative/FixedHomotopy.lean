/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.FixedTarget
public import Nyll.EtaleHomotopy.Relative.TargetFibered

/-!
# Fibers of the projection after taking homotopy classes

The vertical maps form a union of homotopy classes, since the generating
homotopies fix the index arrow. Thus the equivalence over one prescribed
index descends to the categories of homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy.RelativeSystemHR

open RelativeSystem

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] (D : I ⥤ SpecialHypercover (x ≫ f)) (i : I)
  {U V : FixedRelative (D.obj i)}

/-- Vertical restriction preserves homotopy classes. -/
theorem ofVertical_eq {a b : (expand D i).obj U ⟶ (expand D i).obj V}
    (h : (quotient D).map a = (quotient D).map b) :
    ∀ (ea : a.index = 𝟙 i) (eb : b.index = 𝟙 i),
      (quotient (fixedTarget (D.obj i))).map (ofVertical D i a ea) =
        (quotient (fixedTarget (D.obj i))).map (ofVertical D i b eb) := by
  rw [quotient_map_eq_iff] at h
  induction h with
  | rel a b h =>
    intro ea eb
    exact CategoryTheory.Quotient.sound _ ⟨⟨Subsingleton.elim _ _, h.some.source,
      h.some.stationary⟩⟩
  | refl a => exact fun _ _ => rfl
  | symm a b _ ih => exact fun eb ea => (ih ea eb).symm
  | trans a b c hab _ ihab ihbc =>
    intro ea ec
    have eb : b.index = 𝟙 i := (index_eq ((quotient_map_eq_iff a b).mpr hab)).symm.trans ea
    exact (ihab ea eb).trans (ihbc eb ec)

/-- Project the fixed-target category into the homotopy fiber category
of the target index. -/
def strictToFiber : FixedRelative (D.obj i) ⥤ (projection D).Fiber i where
  obj U := ⟨(quotient D).obj ((expand D i).obj U), rfl⟩
  map a := ⟨(quotient D).map ((expand D i).map a),
    IsHomLift.map (projection D) ((quotient D).map ((expand D i).map a))⟩
  map_id _ := Subtype.ext ((expand D i ⋙ quotient D).map_id _)
  map_comp _ _ := Subtype.ext ((expand D i ⋙ quotient D).map_comp _ _)

/-- The comparison from the fixed-target homotopy category to the fiber. -/
def includeFiber : FixedRelativeHR (D.obj i) ⥤ (projection D).Fiber i :=
  CategoryTheory.Quotient.lift _ (strictToFiber D i) fun _ _ _ _ h =>
    Subtype.ext (CategoryTheory.Quotient.sound _ ⟨⟨rfl, h.some.source, h.some.stationary⟩⟩)

instance : (includeFiber D i).Full where
  map_surjective {U V} a := by
    obtain ⟨b, h⟩ := (quotient D).map_surjective (X := (expand D i).obj U.as)
      (Y := (expand D i).obj V.as) a.val
    have e : 𝟙 i = (projection D).map a.val :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) ((includeFiber D i).obj U).val
        ((includeFiber D i).obj V).val (𝟙 i) a.val a.property
    have hb : b.index = 𝟙 i := (congrArg (projection D).map h).trans e.symm
    refine ⟨(quotient _).map (ofVertical D i b hb), Subtype.ext ?_⟩
    exact (congrArg (quotient D).map (expand_ofVertical D i b hb)).trans h

instance : (includeFiber D i).Faithful where
  map_injective {U V} a b h := by
    obtain ⟨c, rfl⟩ := exists_map a
    obtain ⟨d, rfl⟩ := exists_map b
    have e : (quotient D).map ((expand D i).map c) = (quotient D).map ((expand D i).map d) :=
      congrArg Subtype.val h
    have h' := ofVertical_eq D i e rfl rfl
    rw [ofVertical_expand, ofVertical_expand] at h'
    exact h'

instance : (includeFiber D i).EssSurj where
  mem_essImage U := by
    obtain ⟨⟨⟨j, A, p, hp, w⟩⟩, hj⟩ := U
    change j = i at hj
    subst j
    exact ⟨⟨⟨PUnit.unit, A, p, hp, w⟩⟩, ⟨Iso.refl _⟩⟩

instance : (includeFiber D i).IsEquivalence where

/-- The fiber of the projection on homotopy classes consists of the
fixed-target category modulo homotopies relative to the target. -/
def fiberEquivalence : FixedRelativeHR (D.obj i) ≌ (projection D).Fiber i :=
  (includeFiber D i).asEquivalence

end EtaleHomotopy.RelativeSystemHR
