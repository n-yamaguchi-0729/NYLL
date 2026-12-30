/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Pointed
public import Nyll.EtaleHomotopy.Fibration.PointedHypercover
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClasses

/-!
# Pointed fibrations trivialized at a stage

A class is trivial at a pointed hypercover if its restriction to the
vertices admits a section. This condition is independent of the chosen
representative. Pointed frames on a preconnected test scheme give all
such classes, and are compatible with refinement of the hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedFibration

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {P Q : PointedFibration G x}

/-- Isomorphism classes of principal fibrations with a lift of the base point. -/
abbrev Classes (G : Type u) [Group G] (x : T ⟶ X _⦋0⦌) := Quotient (setoid G x)

/-- The class represented by a pointed principal fibration. -/
def isoClass (P : PointedFibration G x) : Classes G x := Quotient.mk _ P

/-- Triviality over a given map transfers across isomorphism. -/
theorem Isomorphic.trivialOver {V : Scheme.{u}} {a : V ⟶ X _⦋0⦌} (h : P.Isomorphic Q)
    (ht : P.descent.TrivialOver a) : Q.descent.TrivialOver a := by
  obtain ⟨φ, _⟩ := h
  obtain ⟨s, hs⟩ := ht
  refine ⟨s ≫ φ.e.hom.app (op ⦋0⦌), Q.descent.principal.trivializes _ ?_⟩
  have e : φ.e.hom.app (op ⦋0⦌) ≫ Q.descent.p = P.descent.p :=
    NatTrans.congr_app φ.over _
  erw [Category.assoc, e]
  exact hs.over

/-- Classes whose restriction to the diagonal vertices is trivial. -/
def trivialClasses (G : Type u) [Group G] (U : PointedHypercover x) : Set (Classes G x) :=
  {q | ∃ P : PointedFibration G x, P.isoClass = q ∧
    P.descent.TrivialOver (U.cover.augmentation.app (op ⦋0⦌))}

/-- Triviality of a class can be checked on any representative. -/
theorem isoClass_mem_iff (P : PointedFibration G x) (U : PointedHypercover x) :
    P.isoClass ∈ trivialClasses G U ↔
      P.descent.TrivialOver (U.cover.augmentation.app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨Q, e, hQ⟩
    exact Isomorphic.trivialOver (Quotient.exact e) hQ
  · exact fun h ↦ ⟨P, rfl, h⟩

/-- A pointed fibration together with a normalized frame on the given hypercover. -/
structure Framed (G : Type u) [Group G] (U : PointedHypercover x) where
  /-- The pointed fibration. -/
  bundle : PointedFibration G x
  /-- A local section on diagonal vertices passing through the chosen lift. -/
  frame : bundle.Frame U.cover U.lift

namespace Framed

variable {U V : PointedHypercover x} (C : Framed G U)

/-- Forget the frame but record that the class is trivialized by the hypercover. -/
def toClass : trivialClasses G U :=
  ⟨C.bundle.isoClass, (isoClass_mem_iff _ _).mpr C.frame.trivialOver⟩

/-- Every class trivial over this cover admits a normalized frame. -/
theorem toClass_surjective [PreconnectedSpace T] (t : T) :
    Function.Surjective (toClass (G := G) (U := U)) := by
  rintro ⟨q, P, hP, ht⟩
  obtain ⟨s⟩ := P.exists_frame U.cover U.lift U.over ht t
  exact ⟨⟨P, s⟩, Subtype.ext hP⟩

/-- Restrict the normalized frame to a finer pointed hypercover. -/
def refine (φ : V ⟶ U) : Framed G V :=
  ⟨C.bundle, C.frame.refine φ.val.down φ.property⟩

/-- Monodromy of a frame, based at the marked component. -/
def representation (t : T) : fundamentalGroup (baseVertex (U.stage t)) →* G :=
  C.frame.cocycle.representation (baseVertex (U.stage t))

/-- Refinement acts by precomposition with the map of fundamental groups. -/
theorem representation_refine (t : T) (φ : V ⟶ U) :
    (C.refine φ).representation t = (C.representation t).comp
      (mapFundamentalGroup (PointedHypercover.stageMap t φ).right
        (map_baseVertex (PointedHypercover.stageMap t φ))) := by
  unfold representation refine
  rw [Frame.cocycle_refine]
  exact C.frame.cocycle.representation_pullback _ (map_baseVertex (PointedHypercover.stageMap t φ))

end Framed

end EtaleHomotopy.PointedFibration
