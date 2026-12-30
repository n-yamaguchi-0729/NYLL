/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClassification

/-!
# Transport supported on a component

Choose paths from a fixed object to each object of its component in
a groupoid. This extends any representation of the automorphism group
to a transport functor, trivial on the remaining components. No
connectedness assumption is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace EtaleHomotopy.EdgeCocycle.Supported

variable {C : Type u} [Groupoid.{v} C] {x y z : C}

open Classical in
/-- Chosen paths, normalized at the base object. -/
def path (x y : C) (h : Nonempty (x ≅ y)) : x ≅ y :=
  if e : x = y then eqToIso e else h.some

/-- The chosen path at the base object is the identity. -/
theorem path_self (x : C) (h : Nonempty (x ≅ x)) : path x x h = Iso.refl x := by
  rw [path, dite_eq_left rfl, eqToIso_refl]

/-- A morphism propagates membership in a component in both directions. -/
theorem connected_iff (x : C) (f : y ⟶ z) :
    Nonempty (x ≅ y) ↔ Nonempty (x ≅ z) :=
  ⟨fun h ↦ ⟨h.some ≪≫ (Groupoid.isoEquivHom _ _).symm f⟩,
    fun h ↦ ⟨h.some ≪≫ ((Groupoid.isoEquivHom _ _).symm f).symm⟩⟩

/-- The loop obtained by joining both ends of an arrow to the base object. -/
def loop (p : x ≅ y) (q : x ≅ z) (f : y ⟶ z) : Aut x :=
  Aut.of (p ≪≫ (Groupoid.isoEquivHom _ _).symm f ≪≫ q.symm)

/-- Composition of arrows becomes multiplication of loops. -/
theorem loop_comp {t : C} (p : x ≅ y) (q : x ≅ z) (r : x ≅ t)
    (f : y ⟶ z) (g : z ⟶ t) :
    loop p r (f ≫ g) = loop q r g * loop p q f := by
  apply Aut.ext
  apply Iso.ext
  change p.hom ≫ (f ≫ g) ≫ r.inv = (p.hom ≫ f ≫ q.inv) ≫ q.hom ≫ g ≫ r.inv
  rw [Category.assoc, Category.assoc, Category.assoc, q.inv_hom_id_assoc]

open Classical in
/-- A representation of the based group, extended by the trivial representation
on every other component. -/
def extend {G : Type w} [Group G] (ρ : Aut x →* G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {y z} f := if hy : Nonempty (x ≅ y) then
    ρ (loop (path x y hy) (path x z ((connected_iff x f).mp hy)) f) else 1
  map_id y := by
    split
    · next h =>
      have e : loop (path x y h) (path x y h) (𝟙 y) = 1 := by
        apply Aut.ext
        apply Iso.ext
        change (path x y h).hom ≫ 𝟙 y ≫ (path x y h).inv = 𝟙 x
        rw [Category.id_comp, Iso.hom_inv_id]
      rw [e, map_one]
      rfl
    · rfl
  map_comp {y z t} f g := by
    rw [SingleObj.comp_as_mul]
    by_cases h : Nonempty (x ≅ y)
    · have hz := (connected_iff x f).mp h
      rw [dite_eq_left h, dite_eq_left hz, dite_eq_left h,
        loop_comp _ (path x z hz), map_mul]
    · have hz := mt (connected_iff x f).mpr h
      rw [dite_eq_right h, dite_eq_right hz, dite_eq_right h, one_mul]

variable {G : Type w} [Group G]

/-- The based loops have their prescribed transport. -/
theorem extend_apply (ρ : Aut x →* G) (γ : Aut x) :
    ((extend ρ).map γ.asIso.hom : G) = ρ γ := by
  classical
  change (if h : Nonempty (x ≅ x) then
    ρ (loop (path x x h) (path x x h) γ.asIso.hom) else 1) = ρ γ
  rw [dite_eq_left (show Nonempty (x ≅ x) from ⟨Iso.refl _⟩), path_self]
  apply congrArg ρ
  apply Aut.ext
  apply Iso.ext
  change 𝟙 x ≫ γ.asIso.hom ≫ 𝟙 x = γ.asIso.hom
  rw [Category.id_comp, Category.comp_id]

/-- Transport outside the component is trivial. -/
theorem extend_outside (ρ : Aut x →* G) (f : y ⟶ z) (h : ¬Nonempty (x ≅ y)) :
    ((extend ρ).map f : G) = 1 := dite_eq_right h

end EtaleHomotopy.EdgeCocycle.Supported
