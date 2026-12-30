/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Simplicial

/-!
# Functoriality on Čech diagonals

In degree `s`, maps to the Čech diagonal are determined by their composites
with the vertex projections. These formulas also describe the natural map
from an arbitrary hypercover to the Čech nerve of its vertex covering.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y Z A B C T : SimplicialObject Scheme.{u}}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- Vertex projection on the diagonal. -/
def diagonalVertex (U : SimplicialHypercover X) (s : SimplexCategoryᵒᵖ)
    (i : Fin (s.unop.len + 1)) : U.diagonal.obj s ⟶ U.vertices.obj s :=
  (U.row s).map (SimplexCategory.const ⦋0⦌ s.unop i) trivial trivial

@[reassoc]
theorem Hom.diagonal_vertex (φ : U.Hom V f) (s : SimplexCategoryᵒᵖ)
    (i : Fin (s.unop.len + 1)) :
    φ.diagonal.app s ≫ V.diagonalVertex s i = U.diagonalVertex s i ≫ φ.vertices.app s :=
  ((φ.app s).naturality (SimplexCategory.const ⦋0⦌ s.unop i) trivial trivial).symm

variable (p : C ⟶ Z) [∀ s, Etale (p.app s)] [∀ s, Surjective (p.app s)]

/-- Projection to any of the factors of a Čech diagonal. -/
def diagonalProj (s : SimplexCategoryᵒᵖ) (i : Fin (s.unop.len + 1)) :
    (cech p).diagonal.obj s ⟶ C.obj s := cechProj p s i

/-- Equality of simplicial maps can be checked after projection to the factors. -/
theorem diagonal_ext_cech {a b : T ⟶ (cech p).diagonal}
    (h : ∀ s i, a.app s ≫ diagonalProj p s i = b.app s ≫ diagonalProj p s i) : a = b := by
  ext s : 1
  exact EtaleDiagram.Cech.hom_ext (p.app s) (n := s.unop.len) (h s)

@[reassoc (attr := simp)]
theorem toCech_diagonal_proj {f : X ⟶ Z} (v : U.vertices ⟶ C) (h : v ≫ p = U.vertexMap ≫ f)
    (s : SimplexCategoryᵒᵖ) (i : Fin (s.unop.len + 1)) :
    (toCech p v h).diagonal.app s ≫ diagonalProj p s i =
      U.diagonalVertex s i ≫ v.app s :=
  toCech_proj p v h s _ i

variable (q : B ⟶ Y) [∀ s, Etale (q.app s)] [∀ s, Surjective (q.app s)]

@[reassoc (attr := simp)]
theorem cechMap_diagonal_proj (g : B ⟶ C) (f : Y ⟶ Z) (w : g ≫ p = q ≫ f)
    (s : SimplexCategoryᵒᵖ) (i : Fin (s.unop.len + 1)) :
    (cechMap p q g f w).diagonal.app s ≫ diagonalProj p s i =
      diagonalProj q s i ≫ g.app s := cechMap_proj p q g f w s _ i

/-- The identity square induces the identity of Čech diagonals. -/
theorem cechMap_diagonal_id (h : 𝟙 C ≫ p = p ≫ 𝟙 Z) :
    (cechMap p p (𝟙 C) (𝟙 Z) h).diagonal = 𝟙 _ := by
  apply diagonal_ext_cech p
  intro s i
  rw [cechMap_diagonal_proj, NatTrans.id_app, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

/-- Čech diagonals preserve composition of squares. -/
theorem cechMap_diagonal_comp (r : A ⟶ X) [∀ s, Etale (r.app s)] [∀ s, Surjective (r.app s)]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ q = r ≫ f) (k : B ⟶ C) (l : Y ⟶ Z)
    (d : k ≫ p = q ≫ l) (e : (g ≫ k) ≫ p = r ≫ f ≫ l) :
    (cechMap p r (g ≫ k) (f ≫ l) e).diagonal =
      (cechMap q r g f w).diagonal ≫ (cechMap p q k l d).diagonal := by
  apply diagonal_ext_cech p
  intro s i
  rw [NatTrans.comp_app, Category.assoc, cechMap_diagonal_proj, cechMap_diagonal_proj,
    cechMap_diagonal_proj_assoc, NatTrans.comp_app]

/-- Precomposition of the canonical vertex map by a map of hypercovers. -/
theorem toCech_diagonal_precomp (φ : U.Hom V f) (g : Y ⟶ Z)
    (v : V.vertices ⟶ C) (h : v ≫ p = V.vertexMap ≫ g)
    (e : (φ.vertices ≫ v) ≫ p = U.vertexMap ≫ f ≫ g) :
    (toCech p (φ.vertices ≫ v) e).diagonal = φ.diagonal ≫ (toCech p v h).diagonal := by
  apply diagonal_ext_cech p
  intro s i
  rw [NatTrans.comp_app, Category.assoc, toCech_diagonal_proj, toCech_diagonal_proj,
    Hom.diagonal_vertex_assoc, NatTrans.comp_app]

/-- Postcomposition of the canonical vertex map by a map of Čech nerves. -/
theorem toCech_diagonal_postcomp (v : U.vertices ⟶ B) (h : v ≫ q = U.vertexMap ≫ f)
    (k : B ⟶ C) (l : Y ⟶ Z) (d : k ≫ p = q ≫ l)
    (e : (v ≫ k) ≫ p = U.vertexMap ≫ f ≫ l) :
    (toCech p (v ≫ k) e).diagonal =
      (toCech q v h).diagonal ≫ (cechMap p q k l d).diagonal := by
  apply diagonal_ext_cech p
  intro s i
  rw [NatTrans.comp_app, Category.assoc, cechMap_diagonal_proj, toCech_diagonal_proj_assoc,
    toCech_diagonal_proj, NatTrans.comp_app]

end SimplicialHypercover

end EtaleHomotopy
