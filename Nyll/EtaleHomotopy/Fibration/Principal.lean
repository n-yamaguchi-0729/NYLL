/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Copies
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Principal fibrations of simplicial schemes

Friedlander, Definition 5.3. A trivialization over a scheme is given by
a section whose right translates exhibit a cartesian square with the
coproduct of copies of the scheme indexed by the group. This form
keeps the trivializing section and its action on points explicit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy

/-- An object over `X` with a right action of the discrete group `G`. -/
structure RightSpace (G : Type u) [Group G] {C : Type v} [Category.{w} C] (X : C) where
  /-- The total space. -/
  Y : C
  /-- The structure morphism. -/
  p : Y ⟶ X
  /-- Right translation. -/
  act : G → (Y ⟶ Y)
  /-- The identity acts trivially. -/
  one : act 1 = 𝟙 Y
  /-- Multiplication acts by successive right translations. -/
  mul : ∀ g h, act (g * h) = act g ≫ act h
  /-- The action preserves the structure morphism. -/
  over : ∀ g, act g ≫ p = p

attribute [reassoc (attr := simp)] RightSpace.over

namespace RightSpace

variable {G : Type u} [Group G] {C : Type v} [Category.{w} C] {X : C}
  {P Q R : RightSpace G X}

/-- An equivariant isomorphism over the base. -/
structure Iso (P Q : RightSpace G X) where
  /-- The isomorphism of total spaces. -/
  e : P.Y ≅ Q.Y
  /-- Compatibility with the structure morphisms. -/
  over : e.hom ≫ Q.p = P.p
  /-- Compatibility with the right actions. -/
  equivariant : ∀ g, P.act g ≫ e.hom = e.hom ≫ Q.act g

attribute [reassoc (attr := simp)] Iso.over
attribute [reassoc] Iso.equivariant

namespace Iso

/-- An isomorphism is determined by its forward map. -/
@[ext]
theorem ext {a b : P.Iso Q} (h : a.e.hom = b.e.hom) : a = b := by
  obtain ⟨a, _, _⟩ := a
  obtain ⟨b, _, _⟩ := b
  obtain rfl : a = b := CategoryTheory.Iso.ext h
  rfl

/-- The identity is equivariant. -/
def refl (P : RightSpace G X) : P.Iso P where
  e := CategoryTheory.Iso.refl _
  over := Category.id_comp _
  equivariant _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Composition of equivariant isomorphisms. -/
def trans (a : P.Iso Q) (b : Q.Iso R) : P.Iso R where
  e := a.e ≪≫ b.e
  over := by rw [CategoryTheory.Iso.trans_hom, Category.assoc, b.over, a.over]
  equivariant g := by
    rw [CategoryTheory.Iso.trans_hom, a.equivariant_assoc, b.equivariant, Category.assoc]

/-- The inverse of an equivariant isomorphism is equivariant. -/
def symm (a : P.Iso Q) : Q.Iso P where
  e := a.e.symm
  over := by rw [CategoryTheory.Iso.symm_hom, ← a.over, a.e.inv_hom_id_assoc]
  equivariant g := by
    rw [CategoryTheory.Iso.symm_hom, ← cancel_mono a.e.hom, Category.assoc, Category.assoc,
      a.e.inv_hom_id, Category.comp_id, a.equivariant, a.e.inv_hom_id_assoc]

end Iso

variable {S T : Scheme.{u}} (B : RightSpace G S)

/-- A trivializing section over `f` identifies the pullback with the
disjoint union of copies of `T` by right translation. -/
def Trivializes (f : T ⟶ S) (s : T ⟶ B.Y) : Prop :=
  IsPullback (Copies.fold T G) (Copies.desc fun g => s ≫ B.act g) f B.p

/-- The equivariant isomorphism defined by a trivializing section. -/
def Trivializes.iso {B : RightSpace G S} {f : T ⟶ S} {s : T ⟶ B.Y}
    (h : B.Trivializes f s) : Copies T G ≅ pullback f B.p := h.isoPullback

/-- A trivializing section lies over the specified map. -/
theorem Trivializes.over {B : RightSpace G S} {f : T ⟶ S} {s : T ⟶ B.Y}
    (h : B.Trivializes f s) : s ≫ B.p = f := by
  have hw := congrArg (Copies.ι T (1 : G) ≫ ·) (show IsPullback _ _ _ _ from h).w
  rw [Copies.ι_fold_assoc, ← Category.assoc, Copies.desc, Copies.ι,
    Sigma.ι_comp_desc, Category.assoc, B.over] at hw
  exact hw.symm

/-- Existence of a trivialization over a given scheme. -/
def TrivialOver (f : T ⟶ S) : Prop := ∃ s, B.Trivializes f s

/-- Local triviality for the étale topology. -/
def IsPrincipal : Prop :=
  ∃ (U : Scheme.{u}) (f : U ⟶ S), Etale f ∧ Surjective f ∧ B.TrivialOver f

/-- Local triviality passes across equivariant isomorphisms. -/
theorem Iso.isPrincipal {P Q : RightSpace G S} (a : P.Iso Q)
    (h : P.IsPrincipal) : Q.IsPrincipal := by
  obtain ⟨U, f, hf, hs, s, e⟩ := h
  refine ⟨U, f, hf, hs, s ≫ a.e.hom, ?_⟩
  have hw : Copies.desc (fun g => (s ≫ a.e.hom) ≫ Q.act g) =
      Copies.desc (fun g => s ≫ P.act g) ≫ a.e.hom := by
    apply Copies.hom_ext
    intro g
    rw [Copies.ι, Copies.desc, Copies.desc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      Category.assoc, Category.assoc, a.equivariant]
  unfold Trivializes
  rw [hw]
  unfold Trivializes at e
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [Category.assoc, a.over, e.w]
  · intro Z x y h₁ h₂
    exact e.hom_ext h₁ ((cancel_mono a.e.hom).mp (by rw [Category.assoc, Category.assoc, h₂]))
  · intro Z x y hy
    obtain ⟨z, h₁, h₂⟩ := e.exists_lift x (y ≫ a.e.inv)
      (by rw [Category.assoc, ← a.over, a.e.inv_hom_id_assoc, hy])
    exact ⟨z, h₁, by rw [← Category.assoc, h₂, Category.assoc, a.e.inv_hom_id, Category.comp_id]⟩

variable {W : SimplicialObject Scheme.{u}} (P : RightSpace G W)

/-- Evaluation of a right action on a simplicial scheme. -/
def level (n : SimplexCategoryᵒᵖ) : RightSpace G (W.obj n) where
  Y := P.Y.obj n
  p := P.p.app n
  act g := (P.act g).app n
  one := congrArg (·.app n) P.one
  mul g h := congrArg (·.app n) (P.mul g h)
  over g := congrArg (·.app n) (P.over g)

end RightSpace

/-- A principal `G`-fibration over a simplicial scheme in the sense of
Friedlander. All morphisms in the indexing simplex category induce
cartesian squares, and the vertex map is étale locally trivial. -/
structure PrincipalFibration (G : Type u) [Group G] (X : SimplicialObject Scheme.{u})
    extends RightSpace G X where
  /-- Local triviality on the vertices. -/
  principal : (toRightSpace.level (op ⦋0⦌)).IsPrincipal
  /-- The structure map is cartesian along all simplicial operators. -/
  cartesian : ∀ {m n} (a : m ⟶ n),
    IsPullback (p.app m) (Y.map a) (X.map a) (p.app n)

namespace PrincipalFibration

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}}

/-- Morphisms of principal fibrations are equivariant isomorphisms over the base. -/
instance : Groupoid (PrincipalFibration G X) where
  Hom P Q := P.toRightSpace.Iso Q.toRightSpace
  id P := RightSpace.Iso.refl P.toRightSpace
  comp a b := a.trans b
  inv a := a.symm
  id_comp a := RightSpace.Iso.ext (Category.id_comp a.e.hom)
  comp_id a := RightSpace.Iso.ext (Category.comp_id a.e.hom)
  assoc a b c := RightSpace.Iso.ext (Category.assoc a.e.hom b.e.hom c.e.hom)
  inv_comp a := RightSpace.Iso.ext a.e.inv_hom_id
  comp_inv a := RightSpace.Iso.ext a.e.hom_inv_id

end PrincipalFibration

end EtaleHomotopy
