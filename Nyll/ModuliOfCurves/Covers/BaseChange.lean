/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Transition

/-!
# Maps between covers on different tests

A square with prescribed map of bases can be read as a map to the
pullback. Its top arrow is recovered by the first projection. We use
this description to glue finite limits and finite colimits of covers.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover.BaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {U V : Scheme.{u}} (f : U ⟶ V) {A : FiniteEtale U} {B C : FiniteEtale V}

/-- The top arrow of the square associated to a map into the canonical base change. -/
def top (a : A ⟶ (FiniteEtale.pullback f).obj B) : A.left ⟶ B.left :=
  a.hom.left ≫ pullback.fst B.hom f

theorem top_over (a : A ⟶ (FiniteEtale.pullback f).obj B) :
    top f a ≫ B.hom = A.hom ≫ f := by
  have h : a.hom.left ≫ pullback.snd B.hom f = A.hom := MorphismProperty.Over.w a
  unfold top
  erw [Category.assoc, pullback.condition, ← Category.assoc, h]

theorem top_isPullback (a : A ≅ (FiniteEtale.pullback f).obj B) :
    IsPullback (top f a.hom) A.hom B.hom f := by
  let W := FiniteEtale.forget U ⋙ Over.forget U
  let : IsIso a.hom.hom.left := inferInstanceAs (IsIso (W.map a.hom))
  have h : IsPullback a.hom.hom.left A.hom (pullback.snd B.hom f) (𝟙 U) :=
    IsPullback.of_horiz_isIso (g := 𝟙 U)
      ⟨(MorphismProperty.Over.w a.hom).trans (Category.comp_id _).symm⟩
  have hh := h.paste_horiz (IsPullback.of_hasPullback B.hom f)
  erw [Category.id_comp] at hh
  exact hh

theorem top_ext {a b : A ⟶ (FiniteEtale.pullback f).obj B} (h : top f a = top f b) :
    a = b := by
  apply (FiniteEtale.forget U).map_injective
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)

theorem top_comp (a : A ⟶ (FiniteEtale.pullback f).obj B) (g : B ⟶ C) :
    top f (a ≫ (FiniteEtale.pullback f).map g) = top f a ≫ g.hom.left := by
  have h : ((FiniteEtale.pullback f).map g).hom.left ≫ pullback.fst C.hom f =
      pullback.fst B.hom f ≫ g.hom.left :=
    finiteEtaleBaseChange_map_left_fst f ((FiniteEtale.equivStacks V).functor.map g)
  change (a.hom.left ≫ ((FiniteEtale.pullback f).map g).hom.left) ≫ pullback.fst C.hom f =
    (a.hom.left ≫ pullback.fst B.hom f) ≫ _
  erw [Category.assoc, h, Category.assoc]
  rfl

theorem comp_top {P : FiniteEtale U} (i : P ⟶ A) (a : A ⟶ (FiniteEtale.pullback f).obj B) :
    top f (i ≫ a) = i.hom.left ≫ top f a :=
  Category.assoc i.hom.left a.hom.left (pullback.fst B.hom f)

/-- Read the given square in the fiber over U. -/
def lift (x : A.left ⟶ B.left) (h : x ≫ B.hom = A.hom ≫ f) :
    A ⟶ (FiniteEtale.pullback f).obj B :=
  MorphismProperty.Over.homMk (pullback.lift x A.hom h) (pullback.lift_snd _ _ _)

theorem top_lift (x : A.left ⟶ B.left) (h : x ≫ B.hom = A.hom ≫ f) :
    top f (lift (A := A) (B := B) f x h) = x :=
  pullback.lift_fst _ _ _

theorem top_evaluation {D : Type*} [Category* D] {r : D ⥤ Scheme.{u}} (X : Cover r)
    {d e : D} (g : d ⟶ e) :
    top (r.map g) ((evaluationIso r g).hom.app X) = X.total.map g :=
  (X.cartesian g).isoPullback_hom_fst

end Nyll.ModuliOfCurves.Cover.BaseChange
