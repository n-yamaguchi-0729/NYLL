/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Frame
public import Nyll.EtaleHomotopy.Fibration.Equivalence
public import Nyll.EtaleHomotopy.Hypercover.Ordinary

/-!
# Pointed principal fibrations and normalized frames

A pointed fibration has a prescribed lift of the base point. Over
a pointed hypercover trivializing it, a change of frame by a single
group element suffices to make a given local section preserve the
point, provided the test scheme is connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A principal fibration with a specified lift of the base point. -/
structure PointedFibration (G : Type u) [Group G] {X : SimplicialObject Scheme.{u}}
    {T : Scheme.{u}} (x : T ⟶ X _⦋0⦌) extends PrincipalFibration G X where
  /-- The marked lift in the vertex scheme. -/
  point : T ⟶ Y _⦋0⦌
  /-- The lift projects to the base point. -/
  over_point : point ≫ p.app (op ⦋0⦌) = x

namespace PointedFibration

open Labels

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {P Q R : PointedFibration G x}

/-- Existence of an equivariant isomorphism over the base preserving the marked lift. -/
def Isomorphic (P Q : PointedFibration G x) : Prop :=
  ∃ φ : P.toRightSpace.Iso Q.toRightSpace, P.point ≫ φ.e.hom.app (op ⦋0⦌) = Q.point

theorem Isomorphic.refl (P : PointedFibration G x) : P.Isomorphic P :=
  ⟨RightSpace.Iso.refl _, Category.comp_id _⟩

theorem Isomorphic.symm (h : P.Isomorphic Q) : Q.Isomorphic P := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, ?_⟩
  change Q.point ≫ φ.e.inv.app (op ⦋0⦌) = P.point
  rw [← hφ, Category.assoc, φ.e.hom_inv_id_app, Category.comp_id]

theorem Isomorphic.trans (h : P.Isomorphic Q) (k : Q.Isomorphic R) : P.Isomorphic R := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := k
  refine ⟨φ.trans ψ, ?_⟩
  change P.point ≫ φ.e.hom.app (op ⦋0⦌) ≫ ψ.e.hom.app (op ⦋0⦌) = R.point
  rw [← Category.assoc, hφ, hψ]

/-- The equivalence relation defining pointed isomorphism classes. -/
instance setoid (G : Type u) [Group G] (x : T ⟶ X _⦋0⦌) :
    Setoid (PointedFibration G x) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

/-- A normalized frame over a pointed hypercover is a local section
through the given lift of the base point. -/
structure Frame (P : PointedFibration G x) (U : SimplicialHypercover X)
    (u : T ⟶ U.diagonal _⦋0⦌) extends PrincipalDescent.Frame P.descent U.augmentation where
  /-- The chosen local section preserves the point. -/
  point : u ≫ s = P.point

variable {U V : SimplicialHypercover X} {u : T ⟶ U.diagonal _⦋0⦌}
  {v : T ⟶ V.diagonal _⦋0⦌}

namespace Frame

variable (C : P.Frame U u) (φ : V.Hom U (𝟙 X)) (hv : v ≫ φ.diagonal.app (op ⦋0⦌) = u)

/-- Refine a frame along a pointed map of hypercovers. -/
def refine : P.Frame V v where
  toFrame := C.toFrame.refine φ.diagonal (φ.diagonal_augmentation.trans (Category.comp_id _))
  point := by
    change v ≫ φ.diagonal.app (op ⦋0⦌) ≫ C.s = P.point
    rw [← Category.assoc, hv, C.point]

theorem cocycle_refine :
    (C.refine φ hv).cocycle = C.cocycle.pullback (components.map φ.diagonal) :=
  C.toFrame.cocycle_refine _ (φ.diagonal_augmentation.trans (Category.comp_id _))

/-- A frame gives a trivialization on the cover of vertices. -/
theorem trivialOver (C : P.Frame U u) : P.descent.TrivialOver (U.augmentation.app (op ⦋0⦌)) :=
  ⟨C.s, C.trivializes⟩

end Frame

/-- Normalize a frame at a point of a preconnected test scheme. -/
theorem exists_frame [PreconnectedSpace T] (P : PointedFibration G x) (U : SimplicialHypercover X)
    (u : T ⟶ U.diagonal _⦋0⦌) (hu : u ≫ U.augmentation.app (op ⦋0⦌) = x)
    (h : P.descent.TrivialOver (U.augmentation.app (op ⦋0⦌))) (t : T) :
    Nonempty (P.Frame U u) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨a, ha⟩ := (hs.comp u).transitive P.point (P.over_point.trans hu.symm)
  let C : PrincipalDescent.Frame P.descent U.augmentation := ⟨s, hs.over⟩
  let b : Labels (U.diagonal _⦋0⦌) G := LocallyConstant.const _ (a t)
  have hb : pull u b = a := LocallyConstant.ext fun z => a.apply_eq_of_preconnectedSpace t z
  refine ⟨C.change b, ?_⟩
  change u ≫ P.descent.shift s b = P.point
  erw [RightSpace.comp_shift, hb]
  exact ha

end PointedFibration

end EtaleHomotopy
