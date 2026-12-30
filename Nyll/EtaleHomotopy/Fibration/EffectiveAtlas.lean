/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Gluing
public import Nyll.EtaleHomotopy.Fibration.AtlasAction
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.CanonicalDatum

/-!
# From effective descent to an atlas

Given a scheme realizing the descent datum of a cocycle, the
isomorphism to the canonical descent datum gives a cartesian chart.
Compatibility with the gluing maps gives exactly the specified
change of labels on overlaps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.CoverCocycle

open Labels Copies CanonicalDatum

variable {G : Type u} {S U T : Scheme.{u}} {f : U ⟶ S} {W Z : Over S}

/-- The canonical descent datum on the scheme over the base. -/
abbrev canonical (f : U ⟶ S) (W : Over S) : DescentDatum f :=
  CanonicalDatum.datum (fun _ : Unit => f) W

theorem canonical_act (v : Z ⟶ component W f) (x : Z ⟶ Over.mk f) :
    (canonical f W).act v x ≫ originalProjection W f = v ≫ originalProjection W f := by
  change (prod.lift v x ≫ CanonicalDatum.transition W f f ≫ prod.snd) ≫
    originalProjection W f = _
  rw [Category.assoc, Category.assoc, transition_original, prod.lift_fst_assoc]

variable [Group G] {C : CoverCocycle G f} (e : C.datum ≅ canonical f W)

/-- The isomorphism over the cover obtained by forgetting the descent datum. -/
def componentIso : bundle U G ≅ (Over.pullback f).obj W :=
  (DescentDatum.forget f).mapIso e

/-- The chart on the descended scheme. -/
def effectiveChart : Copies U G ⟶ W.left :=
  (componentIso e).hom.left ≫ pullback.fst W.hom f

theorem effectiveChart_cartesian : IsPullback (fold U G) (effectiveChart e) f W.hom := by
  let i : Copies U G ≅ pullback W.hom f := (Over.forget U).mapIso (componentIso e)
  have h : i.hom ≫ pullback.snd W.hom f = fold U G := Over.w (componentIso e).hom
  refine IsPullback.flip (IsPullback.of_iso_pullback ⟨?_⟩ i rfl h)
  change (i.hom ≫ pullback.fst W.hom f) ≫ W.hom = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, h]

theorem move_chart (v : Z ⟶ total f G) (x : Z ⟶ Over.mk f) :
    (C.move v x).left ≫ effectiveChart e = v.left ≫ effectiveChart e := by
  have h := (DescentDatum.hom_comm_iff C.datum (canonical f W)
    (e.hom.hom ())).mp (e.hom.comm () ()) v x
  have k : (C.move v x ≫ (Over.map f).map (componentIso e).hom) ≫ originalProjection W f =
      (v ≫ (Over.map f).map (componentIso e).hom) ≫ originalProjection W f := by
    rw [← datum_act]
    exact (congrArg (· ≫ originalProjection W f) h).trans (canonical_act _ _)
  rw [Category.assoc, Category.assoc] at k
  exact congrArg Over.Hom.left k

/-- A point written in the trivialization has its label multiplied
on the left under the change of chart. -/
theorem move_into (v : Z ⟶ total f G) (w : Z ⟶ Over.mk f) (x : Z.left ⟶ U)
    (a : Labels Z.left G) (hv : v.left = into x a) (h : x ≫ f = w.left ≫ f) :
    (C.move v w).left = into w.left (C.c x w.left h * a) := by
  apply into_ext
  · rw [into_fold]
    exact congrArg Over.Hom.left (C.move_pr v w)
  · erw [pull_label_into, pull_label_into]
    have hc : coord v = a := by
      change pull v.left (label U G) = a
      erw [hv, pull_label_into]
    have he : (v ≫ pr f G).left = x := by
      change v.left ≫ fold U G = x
      erw [hv, into_fold]
    rw [hc]
    subst x
    rfl

theorem effectiveChart_transition (x y : T ⟶ U) (h : x ≫ f = y ≫ f) (a : Labels T G) :
    into x a ≫ effectiveChart e = into y (C.c x y h * a) ≫ effectiveChart e := by
  let Z := Over.mk (x ≫ f)
  let v : Z ⟶ total f G := Over.homMk (into x a) (by
    change _ ≫ fold U G ≫ f = x ≫ f
    rw [into_fold_assoc])
  let w : Z ⟶ Over.mk f := Over.homMk y h.symm
  exact (move_chart e v w).symm.trans
    (congrArg (· ≫ effectiveChart e) (move_into (C := C) v w x a rfl h))

/-- An effective scheme descent gives a chart realizing the transition functions. -/
def effectiveAtlas : C.Atlas where
  Y := W.left
  p := W.hom
  chart := effectiveChart e
  cartesian := effectiveChart_cartesian e
  transition := effectiveChart_transition e

theorem nonempty_realization_of_effective [Etale f] [Surjective f]
    (h : C.datum.IsFamilyEffective) : Nonempty C.Realization := by
  obtain ⟨W, ⟨e⟩⟩ := h
  exact ⟨(effectiveAtlas (C := C) (W := W) e.symm).realization⟩

end EtaleHomotopy.CoverCocycle
