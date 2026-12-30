/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Triangles

/-!
# The first-vertex functor

Send a simplex to its first vertex. On a map of simplices take the
inverse of the path from the first vertex of the larger simplex to
the first vertex of the restricted simplex. This functor converts
representations of the fundamental groupoid into local systems.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

open SimplexCategory SSet.FundamentalGroupoid

variable {l m n : SimplexCategory} {x : X.obj (op l)} {y : X.obj (op m)}
  {z : X.obj (op n)}

/-- The path attached to a composite is the composite of the paths in
reverse order. -/
theorem firstPath_comp (a : l ⟶ m) (b : m ⟶ n) (ha : X.map a.op y = x)
    (hb : X.map b.op z = y) {c : l ⟶ n} (h : a ≫ b = c) (hc : X.map c.op z = x) :
    homMk (firstPath b hb) ≫ homMk (firstPath a ha) = homMk (firstPath c hc) := by
  subst c
  unfold firstPath
  apply firstPath_fromFirst (const ⦋0⦌ l 0 ≫ a) b _ hb (Category.assoc _ _ _)

/-- The path attached to the identity is the identity. -/
theorem firstPath_id (x : X.obj (op l)) (h : X.map (𝟙 l).op x = x) :
    homMk (firstPath (𝟙 l) h) = 𝟙 _ := by
  apply (cancel_epi (homMk (firstPath (𝟙 l) h))).mp
  rw [Category.comp_id]
  exact firstPath_comp _ _ h h (Category.id_comp _) h

/-- The functor from the category of simplices to the fundamental groupoid. -/
noncomputable def firstVertexFunctor (X : SSet.{u}) : X.Elementsᵒᵖ ⥤ X.FundamentalGroupoid where
  obj s := .mk (vertexAt s.unop.val 0)
  map a := inv (homMk (firstPath a.unop.hom.unop a.unop.map_val))
  map_id s := by
    have h : X.map (𝟙 s.unop.obj.unop).op s.unop.val = s.unop.val := by
      rw [op_id, X.map_id]
      rfl
    exact (congrArg (fun f ↦ inv f) (firstPath_id s.unop.val h)).trans IsIso.inv_id
  map_comp a b := by
    have h := firstPath_comp a.unop.hom.unop b.unop.hom.unop a.unop.map_val
      b.unop.map_val (c := (a ≫ b).unop.hom.unop) rfl (a ≫ b).unop.map_val
    exact (congrArg (fun f ↦ inv f) h.symm).trans IsIso.inv_comp

/-- The local system associated to a representation of the fundamental groupoid. -/
noncomputable def ofMonodromy (F : X.FundamentalGroupoid ⥤ A) : LocalSystem X A :=
  ⟨firstVertexFunctor X ⋙ F, fun {_ _} a ↦
    inferInstanceAs (IsIso (F.map ((firstVertexFunctor X).map a)))⟩

/-- Pullback from the fundamental groupoid acts on all maps of representations. -/
noncomputable def ofMonodromyFunctor (X : SSet.{u}) (A : Type s) [Category.{v} A] :
    (X.FundamentalGroupoid ⥤ A) ⥤ LocalSystem X A where
  obj := ofMonodromy
  map φ := ObjectProperty.homMk (Functor.whiskerLeft (firstVertexFunctor X) φ)
  map_id _ := rfl
  map_comp _ _ := rfl

end EtaleHomotopy.LocalSystem
