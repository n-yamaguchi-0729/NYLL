/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Pullback

/-!
# The universal property of a rigid product

We allow a pair of arbitrary maps out of the base of the product. The
lifting property includes maps whose base component need only be defined
on the total space of the source cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V W X Y Z : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {r : W ⟶ Z}

/-- A rigid product above the prescribed two base maps. -/
structure IsProductOver (c : RigidCover P r) (a : RigidCover P p) (b : RigidCover P q)
    (f : Z ⟶ X) (g : Z ⟶ Y) (i : W ⟶ U) (j : W ⟶ V) : Prop where
  /-- The first projection. -/
  fst : c.IsHom a f i
  /-- The second projection. -/
  snd : c.IsHom b g j
  /-- A compatible pair of marked maps lifts uniquely. -/
  existsUnique_markedLift : ∀ {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}
    (e : RigidCover P s) (d : T ⟶ Z) (k : T ⟶ U) (l : T ⟶ V),
    e.IsMarkedLift a (d ≫ f) k → e.IsMarkedLift b (d ≫ g) l →
    ∃! t : T ⟶ W, e.IsMarkedLift c d t ∧ t ≫ i = k ∧ t ≫ j = l

namespace IsProductOver

variable {c : RigidCover P r} {a : RigidCover P p} {b : RigidCover P q}
  {f : Z ⟶ X} {g : Z ⟶ Y} {i : W ⟶ U} {j : W ⟶ V}
  {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}

/-- The marked factorization property with explicit equations on geometric points. -/
theorem existsUnique_lift_over (h : c.IsProductOver a b f g i j)
    (e : RigidCover P s) (d : T ⟶ Z) (k : T ⟶ U) (l : T ⟶ V)
    (hk : k ≫ p = d ≫ f)
    (hk' : ∀ {m : P.ι} (x : P.spec m ⟶ S), e.lift x ≫ k = a.lift (e.lift x ≫ d ≫ f))
    (hl : l ≫ q = d ≫ g)
    (hl' : ∀ {m : P.ι} (x : P.spec m ⟶ S), e.lift x ≫ l = b.lift (e.lift x ≫ d ≫ g)) :
    ∃! t : T ⟶ W, t ≫ r = d ∧
      (∀ {m : P.ι} (x : P.spec m ⟶ S), e.lift x ≫ t = c.lift (e.lift x ≫ d)) ∧
      t ≫ i = k ∧ t ≫ j = l := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.existsUnique_markedLift e d k l ⟨hk, hk'⟩ ⟨hl, hl'⟩
  exact ⟨t, ⟨ht.comm, ht.lift_comp, ht'⟩, fun _ h' =>
    (show e.IsMarkedLift c d _ from ⟨h'.1, h'.2.1⟩).unique ht⟩

/-- A pair of rigid morphisms over the two composites uniquely determines
a morphism to the product. -/
theorem existsUnique_lift (h : c.IsProductOver a b f g i j)
    (e : RigidCover P s) (d : S ⟶ Z) (k : T ⟶ U) (l : T ⟶ V)
    (hk : e.IsHom a (d ≫ f) k) (hl : e.IsHom b (d ≫ g) l) :
    ∃! t : T ⟶ W, e.IsHom c d t ∧ t ≫ i = k ∧ t ≫ j = l := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.existsUnique_markedLift e (s ≫ d) k l
    (by rw [Category.assoc]; exact hk.isMarkedLift)
    (by rw [Category.assoc]; exact hl.isMarkedLift)
  exact ⟨t, ⟨ht.isHom, ht'⟩, fun _ h' => h'.1.unique ht.isHom⟩

end IsProductOver

/-- Projection to a rigid covering recovers the label of a selected component. -/
theorem map_eq_of_component_eq (a : RigidCover P p)
    (f : Z ⟶ X) (v : W ⟶ U) (l : ∀ {i : P.ι}, (P.spec i ⟶ Z) → (P.spec i ⟶ W))
    (hv : ∀ {i : P.ι} (z : P.spec i ⟶ Z), l z ≫ v = a.lift (z ≫ f))
    {x y : P.Point Z}
    (h : ConnectedComponents.mk (l x.2 (P.pt x.1)) =
      ConnectedComponents.mk (l y.2 (P.pt y.1))) :
    P.map f x = P.map f y := by
  apply a.bijective.injective
  change ConnectedComponents.mk (a.lift (x.2 ≫ f) (P.pt x.1)) =
    ConnectedComponents.mk (a.lift (y.2 ≫ f) (P.pt y.1))
  rw [← hv, ← hv]
  exact congrArg v.continuous.connectedComponentsMap h

end RigidCover

end EtaleHomotopy
