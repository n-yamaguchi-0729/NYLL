/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FirstVertex

/-!
# Reconstructing a cartesian simplicial scheme from face descent data

Pull back the vertex space along the first vertex in each degree.
The transition on the edge associated to an operator then determines
the unique simplicial map over that operator. The cocycle gives
functoriality, and reversibility of the transition gives cartesianness.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalDescent

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G] {T : Scheme.{u}}
  (D : PrincipalDescent G X) {l m n : SimplexCategoryᵒᵖ}

/-- The total space in each simplicial degree. -/
abbrev space (n : SimplexCategoryᵒᵖ) : Scheme.{u} := pullback (X.map (first n)) D.p

/-- The projection to the base simplex. -/
abbrev base (n : SimplexCategoryᵒᵖ) : D.space n ⟶ X.obj n := pullback.fst _ _

/-- The lift of the first vertex. -/
abbrev vertex (n : SimplexCategoryᵒᵖ) : D.space n ⟶ D.Y := pullback.snd _ _

@[reassoc]
theorem base_first (n : SimplexCategoryᵒᵖ) :
    D.base n ≫ X.map (first n) = D.vertex n ≫ D.p := pullback.condition

theorem space_ext {a b : T ⟶ D.space n}
    (hx : a ≫ D.base n = b ≫ D.base n) (hv : a ≫ D.vertex n = b ≫ D.vertex n) :
    a = b := pullback.hom_ext hx hv

/-- The transport of the universal first vertex. -/
def transport (f : m ⟶ n) : D.space m ⟶ D.Y :=
  (D.path_exists_tgt f (D.base_first m)).choose

theorem transport_rel (f : m ⟶ n) :
    D.Rel (D.base m ≫ X.map (path f)) (D.vertex m) (D.transport f) :=
  (D.path_exists_tgt f (D.base_first m)).choose_spec

theorem transport_over (f : m ⟶ n) :
    (D.base m ≫ X.map f) ≫ X.map (first n) = D.transport f ≫ D.p := by
  rw [← (D.transport_rel f).tgt, Category.assoc, Category.assoc, map_path_tgt]

/-- The simplicial operator on the reconstructed spaces. -/
def map (f : m ⟶ n) : D.space m ⟶ D.space n :=
  pullback.lift (D.base m ≫ X.map f) (D.transport f) (D.transport_over f)

@[reassoc]
theorem map_base (f : m ⟶ n) : D.map f ≫ D.base n = D.base m ≫ X.map f :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem map_vertex (f : m ⟶ n) : D.map f ≫ D.vertex n = D.transport f :=
  pullback.lift_snd _ _ _

theorem map_rel (f : m ⟶ n) (a : T ⟶ D.space m) :
    D.Rel ((a ≫ D.base m) ≫ X.map (path f)) (a ≫ D.vertex m) ((a ≫ D.map f) ≫ D.vertex n) := by
  rw [Category.assoc, Category.assoc, map_vertex]
  exact (D.transport_rel f).comp a

theorem map_id (n : SimplexCategoryᵒᵖ) : D.map (𝟙 n) = 𝟙 _ := by
  apply D.space_ext
  · rw [map_base, X.map_id, Category.comp_id, Category.id_comp]
  · rw [map_vertex, Category.id_comp]
    exact (D.transport_rel _).unique_tgt (D.rel_id (D.base_first _))

theorem map_comp (f : l ⟶ m) (g : m ⟶ n) : D.map (f ≫ g) = D.map f ≫ D.map g := by
  apply D.space_ext
  · rw [map_base, X.map_comp, Category.assoc, map_base, map_base_assoc]
  · rw [map_vertex]
    apply (D.transport_rel _).unique_tgt
    apply D.rel_comp f g (D.transport_rel _)
    have h := D.map_rel g (D.map f)
    rw [map_base, map_vertex] at h
    exact h

theorem map_cartesian (f : m ⟶ n) :
    IsPullback (D.base m) (D.map f) (X.map f) (D.base n) := by
  refine IsPullback.mk' (D.map_base f).symm ?_ ?_
  · intro T a b h₁ h₂
    refine D.space_ext h₁ ?_
    have ha := D.map_rel f a
    rw [h₁, h₂] at ha
    exact ha.unique_src (D.map_rel f b)
  · intro T x b h
    obtain ⟨s, hs⟩ := D.path_exists_src f (x := x) (t := b ≫ D.vertex n)
      (by rw [h, Category.assoc, base_first, Category.assoc])
    have hw := hs.src
    rw [Category.assoc, map_path_src] at hw
    let a := pullback.lift x s hw
    have ha : a ≫ D.base m = x := pullback.lift_fst _ _ _
    have hv : a ≫ D.vertex m = s := pullback.lift_snd _ _ _
    refine ⟨a, ha, D.space_ext ?_ ?_⟩
    · rw [Category.assoc, map_base, ← Category.assoc, ha, h]
    · have he := D.map_rel f a
      rw [ha, hv] at he
      exact he.unique_tgt hs

/-- The reconstructed simplicial scheme. -/
def total : SimplicialObject Scheme.{u} where
  obj := D.space
  map := D.map
  map_id := D.map_id
  map_comp := D.map_comp

/-- The projection from the reconstructed simplicial scheme. -/
def projection : D.total ⟶ X where
  app := D.base
  naturality _ _ := D.map_base

end EtaleHomotopy.PrincipalDescent
