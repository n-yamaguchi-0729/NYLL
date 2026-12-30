/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedTransport
public import Nyll.EtaleHomotopy.Comparison.SetRefinement
public import Nyll.EtaleHomotopy.Comparison.SetRepresentations
public import Nyll.EtaleHomotopy.Fibration.Stage

/-!
# Classification of locally constant sheaves of sets

Corollary 5.8 of Friedlander. Isomorphism classes trivialized at the
vertex open correspond naturally under refinement to local systems
on the diagonal components. Passing to rigid stages gives the comparison
with the étale topological type and with conjugacy classes of representations.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SetSheaf

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) (S : Type u)

/-- A prescribed system with common fiber is realized by an associated sheaf. -/
theorem FrameAt.exists_system (L : LocalSystem (components.obj U.diagonal) (Type u))
    (h : ∀ x : (components.obj U.diagonal) _⦋0⦌, Nonempty (L.fiber x ≅ S)) :
    ∃ a : FrameAt U S, Nonempty (L ≅ a.system) := by
  let b := fun x ↦ (h x).some
  obtain ⟨P, e, he⟩ := PrincipalFibration.exists_frame_cocycle U (L.vertexCocycle b)
  exact ⟨⟨P.associatedSheaf (MonoidHom.id _), P.associatedFrame (MonoidHom.id _) e⟩,
    ⟨P.associatedSystemIso e L b he⟩⟩

theorem FrameAt.systemClass_surjective :
    Function.Surjective (FrameAt.systemClass (U := U) (S := S)) := by
  rintro ⟨_, L, h, rfl⟩
  obtain ⟨a, ⟨e⟩⟩ := FrameAt.exists_system U S L h
  exact ⟨a, Subtype.ext (Quotient.sound
    (s := isIsomorphicSetoid (LocalSystem (components.obj U.diagonal) (Type u))) ⟨e.symm⟩)⟩

variable [(components.obj X).IsConnected]

/-- The fixed-stage correspondence of sheaf and system classes. -/
def classesAtEquiv : classesAt U S ≃ setSystemClasses (components.obj U.diagonal) S :=
  equivOfPresentation FrameAt.sheafClass FrameAt.systemClass
    (FrameAt.sheafClass_surjective U S) (FrameAt.systemClass_surjective U S)
    FrameAt.sheafClass_eq_iff

theorem classesAtEquiv_apply (a : FrameAt U S) :
    classesAtEquiv U S a.sheafClass = a.systemClass :=
  equivOfPresentation_apply _ _ _ _ _ a

/-- The classification commutes with every refinement of the hypercover. -/
theorem classesAtEquiv_refine {V : SimplicialHypercover X} (f : V ⟶ U)
    (x : classesAt U S) :
    classesAtEquiv V S (Set.inclusion (classesAt_mono f S) x) =
      setSystemPullback (components.map f.down.diagonal) S (classesAtEquiv U S x) := by
  obtain ⟨a, rfl⟩ := FrameAt.sheafClass_surjective U S x
  rw [classesAtEquiv_apply]
  exact (classesAtEquiv_apply V S (a.refine f)).trans (FrameAt.systemClass_refine f a)

variable {P : PointFamily.{u}} (Y : P.Base)

theorem RigidFrame.systemClass_surjective :
    Function.Surjective (RigidFrame.systemClass (X := Y) (S := S)) := by
  rintro ⟨_, U, L, h, rfl⟩
  obtain ⟨a, ⟨e⟩⟩ := FrameAt.exists_system (HRR.ordinary Y U) S L h
  refine ⟨⟨U, a⟩, Subtype.ext ?_⟩
  exact (ProSSet.systemAt_eq_iff (etaleType Y) a.system L).mpr
    ⟨U, 𝟙 _, 𝟙 _, ⟨(LocalSystem.pullbackFunctor _ _).mapIso e.symm⟩⟩

/-- Locally constant sheaves correspond to local systems on the étale type. -/
def classesEquiv [(components.obj Y.obj).IsConnected] :
    classes Y.obj S ≃ ProSSet.setSystemClasses (etaleType Y) S :=
  equivOfPresentation RigidFrame.sheafClass RigidFrame.systemClass
    (RigidFrame.sheafClass_surjective Y S) (RigidFrame.systemClass_surjective S Y)
    RigidFrame.sheafClass_eq_iff

theorem classesEquiv_apply [(components.obj Y.obj).IsConnected] (a : RigidFrame Y S) :
    classesEquiv S Y a.sheafClass = a.systemClass :=
  equivOfPresentation_apply _ _ _ _ _ a

/-- The conjugacy class classification by the pointed étale fundamental pro-group. -/
def classesEquivRepresentations {i : P.ι} (Z : PointedBase P i)
    [(components.obj Z.right.obj).IsConnected] :
    classes Z.right.obj S ≃ ProSSet.RepresentationClasses
      (ProSSet.π₁.obj (PointedBase.etaleType Z)) S :=
  (classesEquiv S Z.right).trans (PointedBase.setSystemClassesEquiv Z S)

end EtaleHomotopy.SetSheaf
