/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Rigidity

/-!
# Rigid étale coverings

Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 4.2.
The indexing by geometric points is recorded by a bijection with the
connected components. Over a locally noetherian scheme these components
are open and recover the disjoint union description.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

/-- A separated étale morphism with one distinguished lift of each marked
geometric point, giving exactly one lift in every connected component. -/
structure RigidCover (P : PointFamily.{u}) {U X : Scheme.{u}} (p : U ⟶ X) where
  /-- The projection is étale. -/
  etale : Etale p
  /-- The projection is separated. -/
  separated : IsSeparated p
  /-- The chosen lift of a geometric point. -/
  lift {i : P.ι} (x : P.spec i ⟶ X) : P.spec i ⟶ U
  /-- Each chosen lift projects to the prescribed point. -/
  lift_comp {i : P.ι} (x : P.spec i ⟶ X) : lift x ≫ p = x
  /-- The chosen lifts index precisely the connected components. -/
  bijective : Function.Bijective (fun x : P.Point X =>
    ConnectedComponents.mk (lift x.2 (P.pt x.1)))

namespace RigidCover

variable {P : PointFamily.{u}} {U V W X Y Z : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {r : W ⟶ Z}

attribute [reassoc (attr := simp)] lift_comp

/-- The chosen lift as a marked geometric point of the total space. -/
def marked (a : RigidCover P p) (x : P.Point X) : P.Point U := ⟨x.1, a.lift x.2⟩

/-- Projection recovers the marked geometric point. -/
@[simp]
theorem map_marked (a : RigidCover P p) (x : P.Point X) :
    P.map p (a.marked x) = x := by
  simp only [marked, PointFamily.map, lift_comp]

/-- The components of a rigid cover are indexed by the marked geometric points. -/
def componentEquiv (a : RigidCover P p) : P.Point X ≃ ConnectedComponents U :=
  Equiv.ofBijective (fun x => ConnectedComponents.mk (P.image (a.marked x))) a.bijective

/-- If the marked family sees all scheme points, a rigid cover is surjective. -/
theorem surjective (a : RigidCover P p) (h : P.Covers X) : Surjective p := by
  constructor
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨P.image (a.marked x), congrArg P.image (a.map_marked x)⟩

/-- A map between rigid coverings over a prescribed base map. -/
structure IsHom (a : RigidCover P p) (b : RigidCover P q)
    (f : X ⟶ Y) (g : U ⟶ V) : Prop where
  /-- The square of projections commutes. -/
  comm : g ≫ q = p ≫ f
  /-- The map respects the distinguished lifts. -/
  lift_comp : ∀ {i : P.ι} (x : P.spec i ⟶ X), a.lift x ≫ g = b.lift (x ≫ f)

variable {a : RigidCover P p} {b : RigidCover P q} {c : RigidCover P r}
  {f : X ⟶ Y} {g g' : U ⟶ V}

/-- The identity of a rigid cover. -/
theorem isHom_id (a : RigidCover P p) : a.IsHom a (𝟙 X) (𝟙 U) := by
  constructor
  · rw [Category.id_comp, Category.comp_id]
  · intro i x
    rw [Category.comp_id, Category.comp_id]

/-- Composition over the composite base map. -/
theorem IsHom.comp {f' : Y ⟶ Z} {k : V ⟶ W} (h : a.IsHom b f g) (h' : b.IsHom c f' k) :
    a.IsHom c (f ≫ f') (g ≫ k) := by
  constructor
  · rw [Category.assoc, h'.comm, ← Category.assoc, h.comm, Category.assoc]
  · intro i x
    rw [← Category.assoc, h.lift_comp, h'.lift_comp, Category.assoc]

/-- For a fixed base map, any two rigid maps coincide. -/
theorem IsHom.unique (h : a.IsHom b f g) (h' : a.IsHom b f g') : g = g' := by
  have := b.etale
  have := b.separated
  exact etale_hom_ext_of_components a.marked a.bijective.surjective h.comm h'.comm
    fun x => (h.lift_comp x.2).trans (h'.lift_comp x.2).symm

/-- Map compatibility expressed on the family of marked geometric points. -/
theorem IsHom.map_marked (h : a.IsHom b f g) (x : P.Point X) :
    P.map g (a.marked x) = b.marked (P.map f x) := by
  simp only [marked, PointFamily.map, h.lift_comp]

end RigidCover

end EtaleHomotopy
