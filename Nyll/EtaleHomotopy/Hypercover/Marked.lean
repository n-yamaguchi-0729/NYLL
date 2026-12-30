/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Basic

/-!
# Pointed operators on rigid covers

Degeneracy maps between levels do not in general descend to maps between
the two matching schemes. We express compatibility with the chosen points
without requiring such a descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V W X Y Z : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {r : W ⟶ Z}

/-- A map takes each distinguished geometric point to the distinguished point
over its image. The condition makes sense even when the map of total spaces
does not descend to a map of bases. -/
def Preserves (a : RigidCover P p) (b : RigidCover P q) (g : U ⟶ V) : Prop :=
  ∀ {i : P.ι} (x : P.spec i ⟶ X), a.lift x ≫ g = b.lift (a.lift x ≫ g ≫ q)

variable {a : RigidCover P p} {b : RigidCover P q} {c : RigidCover P r}
  {f : X ⟶ Y} {g g' : U ⟶ V} {h : V ⟶ W}

/-- Rigid maps preserve the chosen geometric points. -/
theorem IsHom.preserves (e : a.IsHom b f g) : a.Preserves b g := by
  intro i x
  rw [e.comm, a.lift_comp_assoc, e.lift_comp]

/-- A pointed map lying over a base map is a morphism of rigid covers. -/
theorem Preserves.isHom (e : a.Preserves b g) (w : g ≫ q = p ≫ f) : a.IsHom b f g := by
  refine ⟨w, ?_⟩
  intro i x
  exact (e x).trans (by rw [w, a.lift_comp_assoc])

/-- The identity preserves the chosen points. -/
theorem preserves_id (a : RigidCover P p) : a.Preserves a (𝟙 U) :=
  a.isHom_id.preserves

/-- Pointedness is stable under composition. -/
theorem Preserves.comp (e : a.Preserves b g) (e' : b.Preserves c h) :
    a.Preserves c (g ≫ h) := by
  intro i x
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, e x, e', c.lift_comp]

/-- A pointed map to a rigid cover is determined by its composite with the projection. -/
theorem Preserves.unique (e : a.Preserves b g) (e' : a.Preserves b g')
    (w : g ≫ q = g' ≫ q) : g = g' := by
  have := b.etale
  have := b.separated
  refine etale_hom_ext_of_components a.marked a.bijective.surjective w rfl ?_
  intro x
  exact (e x.2).trans ((by rw [w] : b.lift (a.lift x.2 ≫ g ≫ q) =
    b.lift (a.lift x.2 ≫ g' ≫ q)).trans (e' x.2).symm)

end RigidCover

end EtaleHomotopy
