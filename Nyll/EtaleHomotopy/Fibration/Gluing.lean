/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.CoverCocycle
public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.SingleMorphismAction

/-!
# The scheme descent datum of a group cocycle

On the discrete bundle over a cover, change the point of the cover
and multiply its group coordinate on the left by the transition
function. The cocycle equation becomes the action law of the Čech
groupoid. This gives descent data in the sense of Stacks 023V.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.CoverCocycle

open Labels Copies

variable {G : Type u} {S U : Scheme.{u}} {f : U ⟶ S}
  {T V : Over S}

/-- The discrete bundle as an object of the slice over the cover. -/
abbrev bundle (U : Scheme.{u}) (G : Type u) : Over U := Over.mk (fold U G)

/-- Its underlying object of the slice over the base. -/
abbrev total (f : U ⟶ S) (G : Type u) : Over S := (Over.map f).obj (bundle U G)

/-- The map from the total space to the cover. -/
abbrev pr (f : U ⟶ S) (G : Type u) : total f G ⟶ Over.mk f := structureMap f (bundle U G)

/-- The group coordinate of a point of the discrete bundle. -/
def coord (v : T ⟶ total f G) : Labels T.left G := pull v.left (label U G)

theorem coord_comp (p : V ⟶ T) (v : T ⟶ total f G) :
    coord (p ≫ v) = pull p.left (coord v) := rfl

theorem point_ext {v w : T ⟶ total f G} (hv : v ≫ pr f G = w ≫ pr f G)
    (hc : coord v = coord w) : v = w := by
  apply Over.OverMorphism.ext
  exact into_ext (congrArg Over.Hom.left hv) hc

variable [Group G] (C : CoverCocycle G f)

/-- The cocycle evaluated on points in the slice over the base. -/
def change (x y : T ⟶ Over.mk f) : Labels T.left G :=
  C.c x.left y.left ((Over.w x).trans (Over.w y).symm)

theorem change_comp (p : V ⟶ T) (x y : T ⟶ Over.mk f) :
    C.change (p ≫ x) (p ≫ y) = pull p.left (C.change x y) :=
  (C.naturality _ _ _ _).symm

theorem change_self (x : T ⟶ Over.mk f) : C.change x x = 1 := C.refl x.left

theorem change_change (x y z : T ⟶ Over.mk f) :
    C.change x z = C.change y z * C.change x y :=
  C.triangle _ _ _ _ _

/-- Change of trivialization on points of the discrete bundle. -/
def move (v : T ⟶ total f G) (x : T ⟶ Over.mk f) : T ⟶ total f G :=
  Over.homMk (into x.left (C.change (v ≫ pr f G) x * coord v)) (by
    change _ ≫ fold U G ≫ f = T.hom
    rw [into_fold_assoc]
    exact Over.w x)

@[reassoc]
theorem move_pr (v : T ⟶ total f G) (x : T ⟶ Over.mk f) :
    C.move v x ≫ pr f G = x :=
  Over.OverMorphism.ext (into_fold _ _)

theorem coord_move (v : T ⟶ total f G) (x : T ⟶ Over.mk f) :
    coord (C.move v x) = C.change (v ≫ pr f G) x * coord v :=
  pull_label_into _ _

theorem move_self (v : T ⟶ total f G) : C.move v (v ≫ pr f G) = v := by
  apply point_ext (C.move_pr _ _)
  rw [coord_move, change_self, one_mul]

theorem move_move (v : T ⟶ total f G) (x y : T ⟶ Over.mk f) :
    C.move (C.move v x) y = C.move v y := by
  apply point_ext
  · rw [move_pr, move_pr]
  · rw [coord_move, move_pr, coord_move, coord_move, C.change_change (v ≫ pr f G) x y, mul_assoc]

theorem comp_move (p : V ⟶ T) (v : T ⟶ total f G) (x : T ⟶ Over.mk f) :
    p ≫ C.move v x = C.move (p ≫ v) (p ≫ x) := by
  apply point_ext
  · rw [Category.assoc, move_pr, move_pr]
  · rw [coord_comp, coord_move, pull_mul, coord_move, coord_comp, Category.assoc, change_comp]

/-- The underlying gluing map on the product over the base. -/
def glue : total f G ⨯ Over.mk f ⟶ Over.mk f ⨯ total f G :=
  prod.lift (prod.fst ≫ pr f G) (C.move prod.fst prod.snd)

@[reassoc]
theorem glue_fst : C.glue ≫ prod.fst = prod.fst ≫ pr f G := prod.lift_fst _ _

@[reassoc]
theorem glue_snd : C.glue ≫ prod.snd = C.move prod.fst prod.snd := prod.lift_snd _ _

theorem glue_over : C.glue ≫ prod.snd ≫ pr f G = prod.snd := by
  rw [glue_snd_assoc, move_pr]

/-- Reversing a change of trivialization gives the inverse gluing map. -/
def glueIso : total f G ⨯ Over.mk f ≅ Over.mk f ⨯ total f G where
  hom := C.glue
  inv := prod.lift (C.move prod.snd prod.fst) (prod.snd ≫ pr f G)
  hom_inv_id := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp, comp_move, glue_snd, glue_fst,
        move_move, move_self]
    · rw [Category.assoc, prod.lift_snd, Category.id_comp, glue_over]
  inv_hom_id := by
    apply prod.hom_ext
    · rw [Category.assoc, glue_fst, Category.id_comp, prod.lift_fst_assoc, move_pr]
    · rw [Category.assoc, glue_snd, Category.id_comp, comp_move, prod.lift_fst, prod.lift_snd,
        move_move, move_self]

theorem gluingAction_eq_move (v : T ⟶ total f G) (x : T ⟶ Over.mk f) :
    gluingAction (bundle U G) C.glue v x = C.move v x := by
  rw [gluingAction, glue_snd, comp_move, prod.lift_fst, prod.lift_snd]

/-- The descent datum of schemes attached to the Čech cocycle. -/
def datum : DescentDatum f :=
  DescentDatum.mk' (bundle U G) (Over.isoMk C.glueIso (by
    change C.glue ≫ prod.map (𝟙 _) (pr f G) = prod.map (pr f G) (𝟙 _)
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, prod.map_fst, Category.comp_id, glue_fst]
    · rw [Category.assoc, prod.map_snd, prod.map_snd, Category.comp_id, glue_over])) (by
    apply (cocycle_iff_gluingAction_act_act (bundle U G) C.glue C.glue_fst C.glue_over).mpr
    intro T v x y
    rw [gluingAction_eq_move, gluingAction_eq_move, gluingAction_eq_move, move_move])

theorem datum_act (v : T ⟶ total f G) (x : T ⟶ Over.mk f) :
    C.datum.act v x = C.move v x := C.gluingAction_eq_move _ _

end EtaleHomotopy.CoverCocycle
