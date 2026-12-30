/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameLocalMap
public import Nyll.EtaleHomotopy.Comparison.VertexCover

/-!
# Independence of the lift to a diagonal open

Two lifts over the same vertex are locally the faces of an edge.
For arbitrary vertices, lift the test open to the corresponding
diagonal simplex and apply compatibility with all face maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {G : Sheaf (etaleTopology X) C} {A B : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G.obj U.vertexOpen (T.obj B))
  (τ : frameSystem U T e ⟶ frameSystem U T d)
  {s : SimplexCategoryᵒᵖ} {V : EtaleOpen X}

/-- Lifts above one and the same base vertex induce equal maps. -/
theorem localMap_eq_of_base (a b : V ⟶ U.vertexOpen) (h : a.base = b.base) :
    localMap U T e d τ a = localMap U T e d τ b := by
  obtain ⟨Z, p, hp, r, hr, hr'⟩ := U.exists_vertical_edge a b h
  apply EtaleOpen.hom_ext_cover G (V := V) p
  rw [← localMap_restrict, ← localMap_restrict, ← hr, ← hr']
  apply congrArg (F.map ((levelInclusion X V.level).map p).op ≫ ·)
  exact (localMap_face U T e d τ r (SimplexCategory.δ (1 : Fin 2)).op).trans
    (localMap_face U T e d τ r (SimplexCategory.δ (0 : Fin 2)).op).symm

theorem localMap_eq_diagonal (a : V ⟶ U.vertexOpen)
    {Z : (X.obj V.level).Etale} (p : Z ⟶ V.obj)
    (r : (levelInclusion X V.level).obj Z ⟶ U.diagonalOpen V.level) (h : r.base = 𝟙 _) :
    localMap U T e d τ ((levelInclusion X V.level).map p ≫ a) = localMap U T e d τ r := by
  refine (localMap_eq_of_base U T e d τ _
    (r ≫ ((diagonalOpens X).obj U).map a.base) ?_).trans (localMap_face U T e d τ r a.base)
  erw [EtaleOpen.comp_base, EtaleOpen.comp_base, h, diagonalOpen_map_base]
  rfl

/-- The induced map above the vertex open is independent of the lift. -/
theorem localMap_eq (a b : V ⟶ U.vertexOpen) :
    localMap U T e d τ a = localMap U T e d τ b := by
  obtain ⟨Z, p, hp, r, hr⟩ := U.exists_diagonal_lift V
  apply EtaleOpen.hom_ext_cover G (V := V) p
  rw [← localMap_restrict, ← localMap_restrict]
  apply congrArg (F.map ((levelInclusion X V.level).map p).op ≫ ·)
  exact (localMap_eq_diagonal U T e d τ a p r hr).trans
    (localMap_eq_diagonal U T e d τ b p r hr).symm

end EtaleHomotopy.EtaleFrame
