/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedSheaf

/-!
# Charts on the associated sheaf

A lift of the vertex map to the principal fibration gives a distinguished
point above each point of a test open lying over the vertices. The
cartesian squares of the fibration ensure naturality in the test open.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration.Associated

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {U : SimplicialHypercover X}
  (e : P.descent.Frame U.augmentation) {V W : EtaleOpen X} (p : V ⟶ U.vertexOpen)

/-- Projection of a point to the chosen vertex of the total space. -/
def vertex : domain P V ⟶ P.Y _⦋0⦌ := lift P V ≫ P.Y.map p.base

/-- The projected point lies over the corresponding vertex of the base. -/
@[reassoc]
theorem vertex_over :
    vertex P p ≫ P.p.app (op ⦋0⦌) = base P V ≫ V.hom ≫ X.map p.base := by
  unfold vertex
  erw [Category.assoc, P.p.naturality, ← Category.assoc, ← SiteMap.fst_hom, Category.assoc]

theorem vertex_ext {T : Scheme.{u}} {x y : T ⟶ domain P V}
    (h : x ≫ base P V = y ≫ base P V)
    (k : x ≫ vertex P p = y ≫ vertex P p) : x = y := by
  apply SiteMap.hom_ext P.p h
  apply (P.cartesian p.base).hom_ext
  · erw [Category.assoc, Category.assoc, ← SiteMap.fst_hom, ← Category.assoc,
      ← Category.assoc, h]
  · rw [Category.assoc, Category.assoc]
    exact k

/-- Domain translation is ordinary right translation on vertex coordinates. -/
@[reassoc]
theorem act_vertex (g : G) :
    act P V g ≫ vertex P p = vertex P p ≫ (P.act g).app (op ⦋0⦌) := by
  unfold vertex
  erw [act_lift_assoc, ← (P.act g).naturality, Category.assoc]

theorem section_over :
    V.hom ≫ X.map p.base = (p.left ≫ e.s) ≫ P.p.app (op ⦋0⦌) := by
  change _ = (p.left ≫ e.s) ≫ P.descent.p
  erw [Category.assoc, e.over]
  exact p.w.symm

/-- The distinguished section in a vertex chart. -/
def origin : V.left ⟶ domain P V :=
  let m := (P.cartesian p.base).lift V.hom (p.left ≫ e.s) (section_over P e p)
  pullback.lift (𝟙 V.left) m ((Category.id_comp _).trans ((P.cartesian p.base).lift_fst _ _ _).symm)

@[reassoc]
theorem origin_base : origin P e p ≫ base P V = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem origin_vertex : origin P e p ≫ vertex P p = p.left ≫ e.s := by
  unfold vertex
  erw [← Category.assoc, pullback.lift_snd]
  exact (P.cartesian p.base).lift_snd _ _ _

/-- Restricting a chart identifies the two distinguished sections. -/
@[reassoc]
theorem origin_map (g : W ⟶ V) :
    origin P e (g ≫ p) ≫ (SiteMap.map P.p g).left = g.left ≫ origin P e p := by
  apply vertex_ext P p
  · erw [Category.assoc, Category.assoc, SiteMap.map_fst, origin_base_assoc,
      origin_base, Category.comp_id]
  · have h : (SiteMap.map P.p g).left ≫ vertex P p = vertex P (g ≫ p) := by
      unfold vertex
      erw [SiteMap.map_snd_assoc, ← P.Y.map_comp]
      rfl
    rw [Category.assoc, h, origin_vertex, Category.assoc, origin_vertex, EtaleOpen.comp_left]
    exact Category.assoc g.left p.left e.s

end EtaleHomotopy.PrincipalFibration.Associated
