/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Category
public import Mathlib.Topology.Homotopy.TopCat.Basic

/-!
# Homotopy-invariant functors of the realization

A contravariant topological functor which identifies homotopic maps
inverts the weak equivalences of simplicial sets after precomposition
with geometric realization.
-/

@[expose] public section

open CategoryTheory Opposite ContinuousMap

universe u v s

namespace EtaleHomotopy

variable {A : Type s} [Category.{v} A] (F : TopCat.{u}ᵒᵖ ⥤ A)
  (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y}, TopCat.Homotopy f g → F.map f.op = F.map g.op)

include hF

/-- A homotopy inverse induces the inverse of the pullback. -/
theorem isIso_map_of_topHomotopyEquiv {X Y : TopCat.{u}} (f : X ⟶ Y)
    (e : X ≃ₕ Y) (h : e.toFun = f.hom) : IsIso (F.map f.op) := by
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  have h₁ : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 X)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id X)
    rw [← h]
    exact e.left_inv
  have h₂ : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 Y)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id Y)
    rw [← h]
    exact e.right_inv
  refine ⟨F.map g.op, ?_, ?_⟩
  · rw [← F.map_comp, ← op_comp, hF h₂.some, op_id, F.map_id]
  · rw [← F.map_comp, ← op_comp, hF h₁.some, op_id, F.map_id]

/-- Such a functor sends weak equivalences of simplicial sets to
isomorphisms by applying it to realizations. -/
theorem inverts_realization_of_homotopyInvariant :
    simplicialWeakEquivalences.op.IsInvertedBy (SSet.toTop.op ⋙ F) := by
  intro X Y f hf
  obtain ⟨e, h⟩ := hf
  exact isIso_map_of_topHomotopyEquiv F hF (SSet.toTop.map f.unop) e h

end EtaleHomotopy
