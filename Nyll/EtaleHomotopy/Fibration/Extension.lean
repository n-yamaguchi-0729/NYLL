/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Reconstruction
public import Nyll.EtaleHomotopy.Fibration.Restriction

/-!
# The principal action on the reconstructed simplicial scheme

Right translation acts on the first vertex. Equivariance of the
transition makes this a simplicial action. In degree zero it recovers
the given principal action, and the two endpoint maps recover the
transition isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalDescent

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G] {T : Scheme.{u}}
  (D : PrincipalDescent G X) {m n : SimplexCategoryᵒᵖ}

/-- Right translation on a reconstructed simplex. -/
def translate (g : G) (n : SimplexCategoryᵒᵖ) : D.space n ⟶ D.space n :=
  pullback.lift (D.base n) (D.vertex n ≫ D.act g)
    (by rw [Category.assoc, D.over, base_first])

@[reassoc]
theorem translate_base (g : G) (n : SimplexCategoryᵒᵖ) :
    D.translate g n ≫ D.base n = D.base n := pullback.lift_fst _ _ _

@[reassoc]
theorem translate_vertex (g : G) (n : SimplexCategoryᵒᵖ) :
    D.translate g n ≫ D.vertex n = D.vertex n ≫ D.act g := pullback.lift_snd _ _ _

theorem translate_naturality (g : G) (f : m ⟶ n) :
    D.map f ≫ D.translate g n = D.translate g m ≫ D.map f := by
  apply D.space_ext
  · rw [Category.assoc, translate_base, Category.assoc, map_base, translate_base_assoc]
  · have ht := D.map_rel f (D.translate g m)
    rw [translate_base, translate_vertex] at ht
    rw [Category.assoc, translate_vertex, map_vertex_assoc]
    exact (D.equivariant (D.transport_rel f) g).unique_tgt ht

/-- Right translation is a simplicial map. -/
def action (g : G) : D.total ⟶ D.total where
  app := D.translate g
  naturality _ _ := D.translate_naturality g

/-- The reconstructed object with its simplicial right action. -/
def rightSpace : RightSpace G X where
  Y := D.total
  p := D.projection
  act := D.action
  one := by
    apply NatTrans.ext
    funext n
    change D.translate 1 n = 𝟙 _
    apply D.space_ext
    · rw [translate_base, Category.id_comp]
    · rw [translate_vertex, D.one, Category.comp_id, Category.id_comp]
  mul g h := by
    apply NatTrans.ext
    funext n
    change D.translate (g * h) n = D.translate g n ≫ D.translate h n
    apply D.space_ext
    · rw [translate_base, Category.assoc, translate_base, translate_base]
    · rw [translate_vertex, D.mul, Category.assoc, translate_vertex, translate_vertex_assoc]
  over g := by
    apply NatTrans.ext
    funext n
    exact D.translate_base g n

theorem vertex_zero_over : D.vertex (op ⦋0⦌) ≫ D.p = D.base (op ⦋0⦌) := by
  rw [← base_first, first_zero, X.map_id, Category.comp_id]

theorem isIso_vertex : IsIso (D.vertex (op ⦋0⦌)) := by
  have : IsIso (X.map (first (op ⦋0⦌))) := by rw [first_zero, X.map_id]; infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (X.map (first (op ⦋0⦌))) D.p))

/-- In degree zero the reconstruction is isomorphic to the original right space. -/
def vertexIso : (D.rightSpace.level (op ⦋0⦌)).Iso D.toRightSpace where
  e := @asIso Scheme.{u} _ (D.space (op ⦋0⦌)) D.Y (D.vertex (op ⦋0⦌)) D.isIso_vertex
  over := D.vertex_zero_over
  equivariant g := D.translate_vertex g (op ⦋0⦌)

/-- The principal fibration associated to a descent datum. -/
def extend : PrincipalFibration G X where
  toRightSpace := D.rightSpace
  principal := D.vertexIso.symm.isPrincipal D.principal
  cartesian := D.map_cartesian

theorem map_first_vertex (n : SimplexCategoryᵒᵖ) :
    D.map (first n) ≫ D.vertex (op ⦋0⦌) = D.vertex n := by
  have h := D.transport_rel (first n)
  rw [path_first] at h
  rw [map_vertex]
  exact h.unique_tgt (D.rel_id (D.base_first n))

theorem rel_faces (a : T ⟶ D.space (op ⦋1⦌)) :
    D.Rel (a ≫ D.base (op ⦋1⦌))
      ((a ≫ D.map (SimplexCategory.δ 1).op) ≫ D.vertex (op ⦋0⦌))
      ((a ≫ D.map (SimplexCategory.δ 0).op) ≫ D.vertex (op ⦋0⦌)) := by
  have h := D.map_rel (SimplexCategory.δ (0 : Fin 2)).op a
  rw [path_zero, X.map_id, Category.comp_id] at h
  rw [← first_one, Category.assoc, map_first_vertex]
  exact h

/-- Restricting the reconstruction gives the original descent datum,
up to the canonical isomorphism at the vertices. -/
def counit : PrincipalDescent.Hom D.extend.descent D where
  toIso := D.vertexIso
  rel {T} {a} {s t} h := by
    obtain ⟨b, rfl, rfl, rfl⟩ := (D.extend.rel_iff a s t).mp h
    exact D.rel_faces b

instance (G : Type u) [Group G] (X : SimplicialObject Scheme.{u}) :
    (PrincipalFibration.restrict G X).EssSurj where
  mem_essImage D := ⟨D.extend, ⟨(Groupoid.isoEquivHom D.extend.descent D).symm D.counit⟩⟩

end EtaleHomotopy.PrincipalDescent
