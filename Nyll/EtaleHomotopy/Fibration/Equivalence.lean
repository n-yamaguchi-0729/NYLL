/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Extension

/-!
# Equivalence of principal fibrations with face descent data

A morphism on the vertices has a unique extension in each degree by
cartesianness over the first vertex. Commutation with the transition
isomorphisms implies naturality for every simplicial operator.
Together with reconstruction this proves Friedlander, Lemma 5.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration

open PrincipalDescent

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G] {T : Scheme.{u}}
  {P Q : PrincipalFibration G X} {m n : SimplexCategoryᵒᵖ}

/-- The first-vertex path of any lifted simplex realizes the transition. -/
theorem rel_path (P : PrincipalFibration G X) (f : m ⟶ n) (b : T ⟶ P.Y.obj m) :
    P.transition.Rel ((b ≫ P.p.app m) ≫ X.map (path f)) (b ≫ P.Y.map (first m))
      ((b ≫ P.Y.map f) ≫ P.Y.map (first n)) := by
  apply (P.rel_iff _ _ _).mpr
  refine ⟨b ≫ P.Y.map (path f), ?_, ?_, ?_⟩
  · rw [Category.assoc, P.p.naturality, Category.assoc]
  · rw [Category.assoc, map_path_src]
    rfl
  · rw [Category.assoc, map_path_tgt]
    exact (Category.assoc b (P.Y.map f) (P.Y.map (first n))).symm

variable (a : PrincipalDescent.Hom P.descent Q.descent)

/-- The underlying map of vertices of a morphism of restricted objects. -/
abbrev onVertices : P.Y _⦋0⦌ ⟶ Q.Y _⦋0⦌ := a.e.hom

theorem onVertices_over :
    onVertices a ≫ Q.p.app (op ⦋0⦌) = P.p.app (op ⦋0⦌) := a.over

theorem onVertices_equivariant (g : G) :
    (P.act g).app (op ⦋0⦌) ≫ onVertices a =
      onVertices a ≫ (Q.act g).app (op ⦋0⦌) := a.equivariant g

/-- The unique map on a degree lying over the given vertex map. -/
def liftAt (n : SimplexCategoryᵒᵖ) : P.Y.obj n ⟶ Q.Y.obj n :=
  (Q.cartesian (first n)).lift (P.p.app n) (P.Y.map (first n) ≫ onVertices a)
    (by rw [Category.assoc, onVertices_over, P.p.naturality])

@[reassoc]
theorem liftAt_over (n : SimplexCategoryᵒᵖ) : liftAt a n ≫ Q.p.app n = P.p.app n :=
  (Q.cartesian (first n)).lift_fst _ _ _

@[reassoc]
theorem liftAt_first (n : SimplexCategoryᵒᵖ) :
    liftAt a n ≫ Q.Y.map (first n) = P.Y.map (first n) ≫ onVertices a :=
  (Q.cartesian (first n)).lift_snd _ _ _

theorem liftAt_zero : liftAt a (op ⦋0⦌) = onVertices a := by
  have h := liftAt_first a (op ⦋0⦌)
  rwa [first_zero, P.Y.map_id, Q.Y.map_id, Category.id_comp, Category.comp_id] at h

theorem liftAt_naturality (f : m ⟶ n) : P.Y.map f ≫ liftAt a n = liftAt a m ≫ Q.Y.map f := by
  apply (Q.cartesian (first n)).hom_ext
  · rw [Category.assoc, liftAt_over, P.p.naturality, Category.assoc, Q.p.naturality,
      liftAt_over_assoc]
  · have h := Q.rel_path f (liftAt a m)
    erw [liftAt_over, liftAt_first] at h
    have h' := P.rel_path f (𝟙 _)
    erw [Category.id_comp, Category.id_comp, Category.id_comp] at h'
    rw [Category.assoc, liftAt_first, ← Category.assoc]
    exact (FaceTransition.Rel.unique_tgt (a.rel h') h)

theorem liftAt_equivariant (g : G) (n : SimplexCategoryᵒᵖ) :
    (P.act g).app n ≫ liftAt a n = liftAt a n ≫ (Q.act g).app n := by
  apply (Q.cartesian (first n)).hom_ext
  · rw [Category.assoc, liftAt_over, ← NatTrans.comp_app, P.over, Category.assoc,
      ← NatTrans.comp_app, Q.over, liftAt_over]
  · rw [Category.assoc, liftAt_first, ← Category.assoc, ← (P.act g).naturality,
      Category.assoc, onVertices_equivariant, Category.assoc, ← (Q.act g).naturality,
      liftAt_first_assoc]

theorem liftAt_comp_inv (n : SimplexCategoryᵒᵖ) :
    liftAt a n ≫ liftAt a.inv n = 𝟙 _ := by
  apply (P.cartesian (first n)).hom_ext
  · rw [Category.assoc, liftAt_over, liftAt_over, Category.id_comp]
  · rw [Category.assoc, liftAt_first, liftAt_first_assoc, Category.id_comp]
    exact (congrArg (P.Y.map (first n) ≫ ·) a.e.hom_inv_id).trans (Category.comp_id _)

/-- Extension of a morphism of descent data to an equivariant simplicial isomorphism. -/
def liftIso : P.toRightSpace.Iso Q.toRightSpace where
  e := NatIso.ofComponents (fun n =>
    ⟨liftAt a n, liftAt a.inv n, liftAt_comp_inv a n, liftAt_comp_inv a.inv n⟩)
    (fun f => liftAt_naturality a f)
  over := NatTrans.ext (funext (liftAt_over a))
  equivariant g := NatTrans.ext (funext (liftAt_equivariant a g))

/-- A morphism is determined by its restriction to degree zero. -/
theorem ext_vertex {a b : P.toRightSpace.Iso Q.toRightSpace}
    (h : a.e.hom.app (op ⦋0⦌) = b.e.hom.app (op ⦋0⦌)) : a = b := by
  apply RightSpace.Iso.ext
  apply NatTrans.ext
  funext n
  apply (Q.cartesian (first n)).hom_ext
  · rw [← NatTrans.comp_app, a.over, ← NatTrans.comp_app, b.over]
  · rw [← a.e.hom.naturality, ← b.e.hom.naturality, h]

variable (G : Type u) [Group G] (X : SimplicialObject Scheme.{u})

instance : (restrict G X).Faithful where
  map_injective {P Q} a b h := by
    apply ext_vertex (P := P) (Q := Q)
    exact congrArg (fun f : PrincipalDescent.Hom P.descent Q.descent => f.e.hom) h

instance : (restrict G X).Full where
  map_surjective {P Q} a := by
    change PrincipalDescent.Hom P.descent Q.descent at a
    exact ⟨liftIso a, PrincipalDescent.Hom.ext (liftAt_zero a)⟩

instance : (restrict G X).IsEquivalence where

/-- Friedlander, Lemma 5.4. The groupoid of principal fibrations is
equivalent to that of vertex fibrations with face descent data. -/
def descentEquivalence : PrincipalFibration G X ≌ PrincipalDescent G X :=
  (restrict G X).asEquivalence

end EtaleHomotopy.PrincipalFibration
