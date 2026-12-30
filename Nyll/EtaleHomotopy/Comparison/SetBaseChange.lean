/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameBaseChange
public import Nyll.EtaleHomotopy.Comparison.SetRefinement
public import Nyll.EtaleHomotopy.Comparison.RigidSetFrames

/-!
# Pullback of framed representatives of sheaf classes

Inverse image restricts to the prescribed classes, both at a fixed
hypercover and at a rigid stage. The induced map on sheaf classes is
independent of the auxiliary data used to make these representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SetSheaf

open EtaleFrame

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y}
  (φ : V.Hom U f) {S : Type u}

/-- The map on all sheaf classes induced by inverse image. -/
def isoClassPullback (f : Y ⟶ X) :
    Quotient (isIsomorphicSetoid (SetSheaf X)) → Quotient (isIsomorphicSetoid (SetSheaf Y)) :=
  Quotient.map (sitePullback f (Type (u + 1))).obj
    (fun _ _ h ↦ ⟨(sitePullback f _).mapIso h.some⟩)

section

variable [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y] (a : FrameAt U S)

/-- The framed representative obtained by inverse image. -/
def FrameAt.frameAtPullback : FrameAt V S :=
  let d := (has_pulled_frame f a.frame (frameModelForTypes _ _) (frameModelForTypes _ _)).choose
  ⟨(sitePullback f _).obj a.sheaf, d.restrict (φ.diagonalBaseMap (op ⦋0⦌))⟩

theorem FrameAt.system_pullback : (a.frameAtPullback φ).system =
    a.system.pullback (components.map φ.diagonal) :=
  frameSystem_baseChange φ uliftFunctor.{u + 1, u} a.frame _
    ((siteAdjunction f _).unit.app a.sheaf).hom
    (has_pulled_frame f a.frame (frameModelForTypes _ _) (frameModelForTypes _ _)).choose_spec

theorem FrameAt.systemClass_pullback :
    (a.frameAtPullback φ).systemClass =
      setSystemPullback (components.map φ.diagonal) S a.systemClass :=
  Subtype.ext (congrArg LocalSystem.isoClass (a.system_pullback φ))

variable [(components.obj X).IsConnected]

include φ in
theorem isoClassPullback_mem_classesAt (x : classesAt U S) :
    isoClassPullback f x.val ∈ classesAt V S := by
  obtain ⟨b, rfl⟩ := FrameAt.sheafClass_surjective U S x
  exact (b.frameAtPullback φ).sheafClass.property

/-- Inverse image on fixed-fiber classes trivialized at the vertices. -/
def classesAtPullback (S : Type u) : classesAt U S → classesAt V S :=
  fun x ↦ ⟨isoClassPullback f x.val, isoClassPullback_mem_classesAt φ x⟩

end

variable {P : PointFamily.{u}} {B D : P.Base} (g : D ⟶ B) (r : RigidFrame B S)

/-- Pull the representative back to the rigid inverse image stage. -/
def RigidFrame.rigidFramePullback : RigidFrame D S :=
  ⟨HRR.pull g.hom r.stage, r.data.frameAtPullback ((HRR.pullMap g.hom r.stage).toHypercover
    (PointFamily.covers_levels D) (PointFamily.covers_levels B))⟩

theorem RigidFrame.systemClass_pullback :
    (r.rigidFramePullback g).systemClass.val =
      (ProSSet.systems (Type u)).map (etaleTypeMap g).op r.systemClass.val := by
  have h := r.data.system_pullback ((HRR.pullMap g.hom r.stage).toHypercover
    (PointFamily.covers_levels D) (PointFamily.covers_levels B))
  refine (congrArg (ProSSet.systemAt (etaleType D) (HRR.pull g.hom r.stage)) h).trans ?_
  exact (ProSSet.systems_map_strict (etaleType D) (Y := etaleType B)
    (etaleTypeStrictMap g).index (etaleTypeStrictMap g).map r.stage r.data.system).symm

/-- Inverse image on locally constant sheaf classes with prescribed stalks. -/
def classesPullback [(components.obj B.obj).IsConnected] (S : Type u) :
    classes B.obj S → classes D.obj S :=
  fun x ↦ ⟨isoClassPullback g.hom x.val, by
    obtain ⟨b, rfl⟩ := RigidFrame.sheafClass_surjective B S x
    exact (b.rigidFramePullback g).sheafClass.property⟩

end EtaleHomotopy.SetSheaf
