/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FixedFiber
public import Nyll.EtaleHomotopy.Comparison.FrameFull
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pro

/-!
# Isomorphism classes of sheaves with prescribed stalks

The set of classes trivialized at a given hypercover is covered by
framed representatives. Their local systems have the prescribed fiber.
Full faithfulness on framed representatives detects equality of classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Two surjective descriptions with precisely the same identifications. -/
def equivOfPresentation {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : B ≃ C :=
  Equiv.ofBijective (fun b ↦ g (hf b).choose) (by
    constructor
    · intro b c hbc
      exact (hf b).choose_spec.symm.trans (((h _ _).mpr hbc).trans (hf c).choose_spec)
    · intro c
      obtain ⟨x, rfl⟩ := hg c
      exact ⟨f x, (h _ _).mp (hf (f x)).choose_spec⟩)

theorem equivOfPresentation_apply {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) (x : A) :
    equivOfPresentation f g hf hg h (f x) = g x :=
  (h _ _).mp (hf (f x)).choose_spec

/-- Classes of systems of sets with a prescribed isomorphism type of fiber. -/
def setSystemClasses (K : SSet.{u}) (S : Type u) :
    Set ((localSystemClasses (Type u)).obj (op K)) :=
  {x | ∃ L : LocalSystem K (Type u),
    (∀ i : K _⦋0⦌, Nonempty (L.fiber i ≅ S)) ∧ L.isoClass = x}

namespace SetSheaf

open EtaleFrame

variable {X : SimplicialObject Scheme.{u}} {U V : SimplicialHypercover X} {S : Type u}

/-- The isomorphism class of a set-valued sheaf. -/
def isoClass (F : SetSheaf X) : Quotient (isIsomorphicSetoid (SetSheaf X)) :=
  Quotient.mk _ F

/-- Isomorphism classes of locally constant sheaves with the given stalks. -/
def classes (X : SimplicialObject Scheme.{u}) (S : Type u) :
    Set (Quotient (isIsomorphicSetoid (SetSheaf X))) :=
  {x | ∃ F : SetSheaf X, Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F ∧
    HasStalks F (uliftFunctor.{u + 1, u}.obj S) ∧ isoClass F = x}

/-- The classes trivialized on the vertices of a given hypercover. -/
def classesAt (U : SimplicialHypercover X) (S : Type u) :
    Set (Quotient (isIsomorphicSetoid (SetSheaf X))) :=
  {x | ∃ F : SetSheaf X, Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F ∧
    HasStalks F (uliftFunctor.{u + 1, u}.obj S) ∧ ConstantAtVertices U F ∧ isoClass F = x}

/-- A framed representative of a class trivialized at a hypercover. -/
structure FrameAt (U : SimplicialHypercover X) (S : Type u) where
  /-- The sheaf. -/
  sheaf : SetSheaf X
  /-- The choice of a frame with the prescribed model. -/
  frame : EtaleFrame sheaf.obj U.vertexOpen (uliftFunctor.{u + 1, u}.obj S)

namespace FrameAt

variable [LocallyNoetherianLevels X] (a b : FrameAt U S)

/-- The local system defined by a trivialization at the vertices. -/
abbrev system : LocalSystem (components.obj U.diagonal) (Type u) :=
  frameSystem U uliftFunctor.{u + 1, u} a.frame

/-- The system class of a framed sheaf. -/
def systemClass : setSystemClasses (components.obj U.diagonal) S :=
  ⟨a.system.isoClass, a.system, fun _ ↦ ⟨Iso.refl S⟩, rfl⟩

/-- The sheaf class of a framed sheaf. -/
def sheafClass : classesAt U S :=
  ⟨isoClass a.sheaf, a.sheaf, locallyConstant U a.frame, hasStalks U a.frame,
    ⟨_, ⟨(typeTrivialization a.frame).symm⟩⟩, rfl⟩

theorem sheafClass_surjective (U : SimplicialHypercover X) (S : Type u)
    [(components.obj X).IsConnected] :
    Function.Surjective (sheafClass (U := U) (S := S)) := by
  rintro ⟨_, F, h, k, l, rfl⟩
  obtain ⟨e⟩ := (nonempty_iff U (F := F)).mpr ⟨h, k, l⟩
  exact ⟨⟨F, e⟩, rfl⟩

theorem sheafClass_eq_iff :
    a.sheafClass = b.sheafClass ↔ a.systemClass = b.systemClass := by
  constructor
  · intro h
    have k : Nonempty (a.sheaf ≅ b.sheaf) :=
      Quotient.exact (s := isIsomorphicSetoid (SetSheaf X)) (congrArg Subtype.val h)
    exact Subtype.ext (Quotient.sound (s := isIsomorphicSetoid
      (LocalSystem (components.obj U.diagonal) (Type u)))
        ⟨frameSystemIso U uliftFunctor.{u + 1, u} a.frame b.frame
          ((sheafToPresheaf _ _).mapIso k.some)⟩)
  · intro h
    have k : Nonempty (a.system ≅ b.system) :=
      Quotient.exact (s := isIsomorphicSetoid (LocalSystem (components.obj U.diagonal) (Type u)))
        (congrArg Subtype.val h)
    exact Subtype.ext (Quotient.sound (s := isIsomorphicSetoid (SetSheaf X))
      ⟨isoOfFrameSystem U uliftFunctor.{u + 1, u} a.frame b.frame k.some⟩)

/-- The same sheaf with its frame pulled back along a refinement. -/
def refine (f : V ⟶ U) : FrameAt V S := ⟨a.sheaf, a.frame.refineFrame f⟩

theorem system_refine (f : V ⟶ U) :
    (a.refine f).system = a.system.pullback (components.map f.down.diagonal) :=
  frameSystem_pullback uliftFunctor.{u + 1, u} a.frame f

end FrameAt

end SetSheaf

end EtaleHomotopy
