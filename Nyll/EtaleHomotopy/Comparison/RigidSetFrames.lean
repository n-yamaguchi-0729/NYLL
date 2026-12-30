/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SetClasses

/-!
# Rigid presentations of locally constant sheaves of sets

Every locally constant sheaf with fixed stalks has a vertex frame at
some rigid hypercover. Two such frames present isomorphic sheaves if
and only if they yield the same isomorphism class of systems on the
étale topological type.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Local systems of sets with prescribed fiber on a pro-simplicial set,
specified by a representative at some stage. -/
def ProSSet.setSystemClasses (Y : ProSSet.{u}) (S : Type u) :
    Set ((ProSSet.systems (Type u)).obj (op Y)) :=
  {x | ∃ (i : Y.I) (L : LocalSystem (Y.diagram.obj i) (Type u)),
    (∀ j : Y.diagram.obj i _⦋0⦌, Nonempty (L.fiber j ≅ S)) ∧
      ProSSet.systemAt Y i L = x}

namespace SetSheaf

open EtaleFrame

variable {P : PointFamily.{u}} {X : P.Base} {S : Type u}

/-- A presentation by a frame at some rigid stage. -/
structure RigidFrame (X : P.Base) (S : Type u) where
  /-- The rigid stage. -/
  stage : HRR P X.obj
  /-- A framed sheaf on this stage. -/
  data : FrameAt (HRR.ordinary X stage) S

namespace RigidFrame

variable (a b : RigidFrame X S)

/-- The class of the sheaf after forgetting the choice of a stage. -/
def sheafClass : classes X.obj S :=
  ⟨isoClass a.data.sheaf, a.data.sheaf, locallyConstant _ a.data.frame,
    hasStalks _ a.data.frame, rfl⟩

/-- The class of its local system on the étale type. -/
def systemClass : ProSSet.setSystemClasses (etaleType X) S :=
  ⟨ProSSet.systemAt (etaleType X) a.stage a.data.system,
    a.stage, a.data.system, fun _ ↦ ⟨Iso.refl S⟩, rfl⟩

theorem sheafClass_surjective (X : P.Base) (S : Type u) [(components.obj X.obj).IsConnected] :
    Function.Surjective (sheafClass (X := X) (S := S)) := by
  rintro ⟨_, F, hF, hs, rfl⟩
  obtain ⟨d, _⟩ := StageFrame.exists_over X F (fun _ _ t ↦ ofTypeTrivialization t)
    (IsCofiltered.nonempty (C := HRR P X.obj)).some
  obtain ⟨x⟩ := exists_geometricPoint X.obj
  let e := d.frame.changeFiber (((hasStalks _ d.frame x).some).symm ≪≫ (hs x).some)
  exact ⟨⟨d.stage, F, e⟩, rfl⟩

theorem sheafClass_eq_iff :
    a.sheafClass = b.sheafClass ↔ a.systemClass = b.systemClass := by
  constructor
  · intro h
    have k : Nonempty (a.data.sheaf ≅ b.data.sheaf) :=
      Quotient.exact (s := isIsomorphicSetoid (SetSheaf X.obj)) (congrArg Subtype.val h)
    exact Subtype.ext (frameSystemClass_eq X uliftFunctor.{u + 1, u} a.data.frame b.data.frame
      ((sheafToPresheaf _ _).mapIso k.some))
  · intro h
    obtain ⟨W, i, j, k⟩ :=
      (ProSSet.systemAt_eq_iff (etaleType X) a.data.system b.data.system).mp
        (congrArg Subtype.val h)
    change Nonempty (a.data.system.pullback ((HRR.diagram X).map i) ≅
      b.data.system.pullback ((HRR.diagram X).map j)) at k
    erw [← vertexSystem_pullback, ← vertexSystem_pullback] at k
    exact Subtype.ext (Quotient.sound (s := isIsomorphicSetoid (SetSheaf X.obj))
      ⟨isoOfFrameSystem (HRR.ordinary X W) uliftFunctor.{u + 1, u} _ _ k.some⟩)

end RigidFrame

end SetSheaf

end EtaleHomotopy
