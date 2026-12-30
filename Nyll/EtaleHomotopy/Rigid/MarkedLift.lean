/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.RigidificationLift

/-!
# Lifts preserving the marked geometric points

In a simplicial construction the map to the next base need not descend
along the source cover. We therefore allow the prescribed base map to
start on the total space of the source.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V X Y T S : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {s : T ⟶ S}

/-- A lift of a map on the total space which carries the chosen points
to the distinguished lifts over their images. -/
structure IsMarkedLift (c : RigidCover P s) (a : RigidCover P p)
    (d : T ⟶ X) (u : T ⟶ U) : Prop where
  /-- Projection recovers the given morphism. -/
  comm : u ≫ p = d
  /-- The map preserves the marked lifts over the induced point map. -/
  lift_comp : ∀ {i : P.ι} (x : P.spec i ⟶ S), c.lift x ≫ u = a.lift (c.lift x ≫ d)

variable {a : RigidCover P p} {b : RigidCover P q} {c : RigidCover P s}
  {d : T ⟶ X} {u u' : T ⟶ U} {e : S ⟶ X}

/-- A marked lift is unique even when its base map is only given on the total space. -/
theorem IsMarkedLift.unique (h : c.IsMarkedLift a d u) (h' : c.IsMarkedLift a d u') :
    u = u' := by
  have := a.etale
  have := a.separated
  exact etale_hom_ext_of_components c.marked c.bijective.surjective h.comm h'.comm
    fun x => (h.lift_comp x.2).trans (h'.lift_comp x.2).symm

/-- A rigid map is a marked lift of the composite through the source base. -/
theorem IsHom.isMarkedLift (h : c.IsHom a e u) : c.IsMarkedLift a (s ≫ e) u :=
  ⟨h.comm, by intro i x; rw [c.lift_comp_assoc, h.lift_comp]⟩

/-- A marked lift over a map through the base is a rigid morphism. -/
theorem IsMarkedLift.isHom (h : c.IsMarkedLift a (s ≫ e) u) : c.IsHom a e u :=
  ⟨h.comm, by intro i x; rw [h.lift_comp, c.lift_comp_assoc]⟩

/-- A marked lift followed by a rigid morphism remains a marked lift. -/
theorem IsMarkedLift.comp {f : X ⟶ Y} {g : U ⟶ V} (h : c.IsMarkedLift a d u)
    (k : a.IsHom b f g) : c.IsMarkedLift b (d ≫ f) (u ≫ g) := by
  constructor
  · rw [Category.assoc, k.comm, ← Category.assoc, h.comm]
  · intro i x
    rw [← Category.assoc, h.lift_comp, k.lift_comp, Category.assoc]

/-- The universal property of rigidification for maps with a base map
defined on the total space of a rigid cover. -/
theorem IsRigidification.existsUnique_markedLift [IsLocallyNoetherian X]
    {W : Scheme.{u}} {r : W ⟶ X} {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ W)}
    {g : U ⟶ W} (h : IsRigidification r l a g) [IsLocallyNoetherian S]
    (c : RigidCover P s) (d : T ⟶ X) (k : T ⟶ W)
    (hk : k ≫ r = d)
    (hm : ∀ {i : P.ι} (x : P.spec i ⟶ S), c.lift x ≫ k = l (c.lift x ≫ d)) :
    ∃! v : T ⟶ U, c.IsMarkedLift a d v ∧ v ≫ g = k := by
  have := c.isLocallyNoetherian
  obtain ⟨v, ⟨hv, hv'⟩, _⟩ := h.existsUnique_lift_to c.marked c.bijective k
    (fun x => c.lift x.2 ≫ d) (fun x => hm x.2)
  have hh : c.IsMarkedLift a d v :=
    ⟨by rw [← h.comm, ← Category.assoc, hv, hk], fun {i} x => hv' ⟨i, x⟩⟩
  exact ⟨v, ⟨hh, hv⟩, fun _ h' => h'.1.unique hh⟩

/-- The universal property of rigidification applied to a map out of
another rigid cover. -/
theorem IsRigidification.existsUnique_isHom [IsLocallyNoetherian X]
    {W : Scheme.{u}} {r : W ⟶ X} {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ W)}
    {g : U ⟶ W} (h : IsRigidification r l a g)
    [IsLocallyNoetherian Y] (b : RigidCover P q) (f : Y ⟶ X) (k : V ⟶ W)
    (hk : k ≫ r = q ≫ f)
    (hm : ∀ {i : P.ι} (y : P.spec i ⟶ Y), b.lift y ≫ k = l (y ≫ f)) :
    ∃! u : V ⟶ U, b.IsHom a f u ∧ u ≫ g = k := by
  obtain ⟨v, ⟨hv, hv'⟩, _⟩ := h.existsUnique_markedLift b (q ≫ f) k hk
    (by intro i y; rw [b.lift_comp_assoc, hm])
  exact ⟨v, ⟨hv.isHom, hv'⟩, fun _ h' => h'.1.unique hv.isHom⟩

end RigidCover

end EtaleHomotopy
