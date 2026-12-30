/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.RigidSetFrames
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Classification
public import Nyll.EtaleHomotopy.TopologicalType.Pointed

/-!
# Fixed fibers and conjugacy classes

At every stage of a pointed connected pro-space the fiber condition
can be checked at the base vertex. Thus the unpointed classes of set
systems with fixed fiber are classified by conjugacy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace ProSSet

variable (Y : Pro.{u + 1, u + 1} PointedSSet.{u}) (S : Type u)
  [hY : ∀ i : Y.I, (Y.diagram.obj i).right.IsPreconnected]

theorem setSystemClasses_eq :
    setSystemClasses (unpointed Y) S = systemsWithFiber Y S := by
  ext c
  constructor
  · rintro ⟨i, L, hL, rfl⟩
    exact (systemAt_mem_systemsWithFiber_iff Y S i L).mpr (hL _)
  · rintro ⟨L, rfl⟩
    refine ⟨L.index, L.system, fun x ↦ ?_, rfl⟩
    let K := (Y.diagram.obj L.index).right
    have := hY L.index
    let b := baseVertex (Y.diagram.obj L.index)
    obtain ⟨e⟩ := nonempty_iso_of_π₀_eq (Subsingleton.elim
      (SSet.π₀.mk (X := K) x) (SSet.π₀.mk b))
    exact ⟨L.system.monodromy.mapIso e ≪≫ L.frame⟩

/-- The conjugacy class associated to a system with the prescribed fiber. -/
def setSystemClassesEquiv :
    setSystemClasses (unpointed Y) S ≃ RepresentationClasses (π₁.obj Y) S :=
  (Equiv.subtypeEquivRight (Set.ext_iff.mp (setSystemClasses_eq Y S))).trans
    (systemsWithFiberEquiv Y S)

theorem setSystemClassesEquiv_apply (L : FramedSystem Y S)
    (h : L.systemClass ∈ setSystemClasses (unpointed Y) S) :
    setSystemClassesEquiv Y S ⟨L.systemClass, h⟩ = L.representationClass :=
  systemsWithFiberEquiv_apply Y S L

end ProSSet

namespace PointedBase

variable {P : PointFamily.{u}} {i : P.ι} (X : PointedBase P i)
  [(components.obj X.right.obj).IsConnected] (S : Type u)

/-- Every stage of the pointed étale type of a connected scheme is preconnected. -/
theorem stage_preconnected (U : (etaleType X).I) :
    ((etaleType X).diagram.obj U).right.IsPreconnected := by
  have := EtaleFrame.connected_diagonal (HRR.ordinary X.right U)
  exact inferInstanceAs ((components.obj (HRR.ordinary X.right U).diagonal).IsPreconnected)

/-- Conjugacy classes of homomorphisms into the automorphism group of the
fiber classify set systems on the étale topological type. -/
def setSystemClassesEquiv :
    ProSSet.setSystemClasses (EtaleHomotopy.etaleType X.right) S ≃
      ProSSet.RepresentationClasses (ProSSet.π₁.obj (etaleType X)) S := by
  have := stage_preconnected X
  exact ProSSet.setSystemClassesEquiv (etaleType X) S

end PointedBase

end EtaleHomotopy
