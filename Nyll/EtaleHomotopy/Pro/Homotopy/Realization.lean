/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Adjoint
public import Nyll.EtaleHomotopy.Pro.Homotopy.Category

/-!
# Realization of a simplicial homotopy

A simplicial homotopy gives a genuine continuous homotopy on geometric
realizations. The construction uses the prism triangulation and the
realization–singular set adjunction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

/-- Geometric realization carries simplicial homotopies to continuous
homotopies, with no fibrancy hypothesis on either simplicial set. -/
noncomputable def realizeSimplicialHomotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    TopCat.Homotopy (SSet.toTop.map f) (SSet.toTop.map g) := by
  have h := Prism.homotopy (H.h ≫ sSetTopAdj.unit.app Y)
  rw [← Category.assoc, H.h₀, ← Category.assoc, H.h₁,
    sSetTopAdj.homEquiv_naturality_left_symm, sSetTopAdj.homEquiv_naturality_left_symm,
    sSetTopAdj.homEquiv_symm_unit, Category.comp_id, Category.comp_id] at h
  exact h

/-- A simplicial deformation retraction is a weak equivalence. -/
theorem simplicialWeakEquivalence_of_deformation {p : X ⟶ Y} {i : Y ⟶ X}
    (h : i ≫ p = 𝟙 Y) (H : SSet.Homotopy (p ≫ i) (𝟙 X)) :
    simplicialWeakEquivalences p := by
  refine ⟨⟨(SSet.toTop.map p).hom, (SSet.toTop.map i).hom, ?_, ?_⟩, rfl⟩
  · have e := realizeSimplicialHomotopy H
    rw [SSet.toTop.map_comp, SSet.toTop.map_id] at e
    exact ⟨e⟩
  · change ContinuousMap.Homotopic (SSet.toTop.map i ≫ SSet.toTop.map p).hom
      (TopCat.Hom.hom (𝟙 (SSet.toTop.obj Y)))
    rw [← SSet.toTop.map_comp, h, SSet.toTop.map_id]

end EtaleHomotopy
