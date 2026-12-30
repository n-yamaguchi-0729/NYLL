/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Map
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Applying a tower to a pro-object

A functor sending objects of `C` to inverse diagrams of shape `J` in
`D` extends to pro-objects by indexing the result over the product
`J × I`. The class of a stage map is sent to the same component of its
image diagram. This makes the construction functorial on all pro-maps.
-/

@[expose] public section

open CategoryTheory Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Tower

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : Type} [SmallCategory J] [IsCofiltered J] (F : C ⥤ J ⥤ D)
  (X : Pro.{w, t} C) {T U : C}

/-- The diagram on the product index, with tower degree first. -/
def obj : Pro.{w, t} D := of (Functor.uncurry.obj (X.diagram ⋙ F).flip)

/-- Transition maps act first in the tower and then in the source diagram. -/
theorem obj_map {j k : J} {i i' : X.I} (a : j ⟶ k) (b : i ⟶ i') :
    (obj F X).diagram.map (Prod.mkHom a b) =
      (F.obj (X.diagram.obj i)).map a ≫ (F.map (X.diagram.map b)).app k := rfl

/-- At a fixed tower degree, a class of maps to `T` gives a class
of maps to the same degree of `F.obj T`. -/
def applyTo (j : J) : X.To T → (obj F X).To ((F.obj T).obj j) :=
  X.desc (fun i f ↦ (obj F X).stage (j, i) ((F.map f).app j)) fun {i i'} a f ↦ by
    have e : (obj F X).diagram.map (Prod.mkHom (𝟙 j) a) = (F.map (X.diagram.map a)).app j := by
      erw [obj_map, (F.obj (X.diagram.obj i)).map_id, Category.id_comp]
    rw [F.map_comp, NatTrans.comp_app, ← e]
    exact (obj F X).stage_refine (Prod.mkHom (𝟙 j) a) _

/-- The formula for a representative at one source stage. -/
theorem applyTo_stage (j : J) (i : X.I) (f : X.diagram.obj i ⟶ T) :
    applyTo F X j (X.stage i f) = (obj F X).stage (j, i) ((F.map f).app j) := rfl

/-- Applying a tower at a fixed degree preserves postcomposition. -/
theorem applyTo_post (j : J) (a : T ⟶ U) (x : X.To T) :
    applyTo F X j (X.post a x) = (obj F X).post ((F.map a).app j) (applyTo F X j x) := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rw [post_stage, applyTo_stage, F.map_comp, NatTrans.comp_app]
  rfl

/-- Moving along the tower acts by postcomposition with the transition. -/
theorem applyTo_transition {j k : J} (a : j ⟶ k) (x : X.To T) :
    (obj F X).post ((F.obj T).map a) (applyTo F X j x) = applyTo F X k x := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  have e : (obj F X).diagram.map (Prod.mkHom a (𝟙 i)) =
      (F.obj (X.diagram.obj i)).map a := by
    rw [obj_map, X.diagram.map_id, F.map_id, NatTrans.id_app, Category.comp_id]
  erw [applyTo_stage, applyTo_stage, post_stage, ← (F.map f).naturality, ← e]
  exact (obj F X).stage_refine (Prod.mkHom a (𝟙 i)) _

variable {X} {Y Z : Pro.{w, t} C}

/-- The pro-morphism obtained by applying the tower to a pro-morphism. -/
def map (f : X ⟶ Y) : obj F X ⟶ obj F Y where
  app j := applyTo F X j.1 (f.app j.2)
  naturality {i j} a := by
    change (obj F X).post ((F.obj (Y.diagram.obj i.2)).map a.1 ≫
      (F.map (Y.diagram.map a.2)).app j.1) (applyTo F X i.1 (f.app i.2)) =
        applyTo F X j.1 (f.app j.2)
    rw [post_comp, applyTo_transition, ← applyTo_post, f.naturality]

/-- Applying the tower commutes with pullback of classes into a fixed target. -/
theorem applyTo_pull (f : X ⟶ Y) (j : J) (x : Y.To T) :
    applyTo F X j (f.pull x) = (map F f).pull (applyTo F Y j x) := by
  obtain ⟨i, a, rfl⟩ := Y.exists_stage x
  exact applyTo_post F X j a (f.app i)

/-- Applying a tower preserves identities. -/
theorem map_id (X : Pro.{w, t} C) : map F (𝟙 X) = 𝟙 (obj F X) := by
  refine Hom.ext fun ⟨j, i⟩ ↦ ?_
  change (obj F X).stage (j, i) ((F.map (𝟙 (X.diagram.obj i))).app j) =
    (obj F X).stage (j, i) (𝟙 _)
  rw [F.map_id, NatTrans.id_app]
  rfl

/-- Applying a tower preserves composition. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map F (f ≫ g) = map F f ≫ map F g :=
  Hom.ext fun j ↦ applyTo_pull F f j.1 (g.app j.2)

/-- The functor extending a tower to pro-objects. -/
def extend : Pro.{w, t} C ⥤ Pro.{w, t} D where
  obj := obj F
  map := map F
  map_id := map_id F
  map_comp := map_comp F

end EtaleHomotopy.Pro.Tower
