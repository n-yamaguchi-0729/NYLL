/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SetRepresentations
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.ClassificationNaturality

/-!
# Functoriality of the fixed-fiber equivalence

Inverse image along a pro-morphism preserves the prescribed fiber.
On connected pointed types it corresponds to precomposition of
representations by the induced morphism of fundamental pro-groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace ProSSet

/-- Pullback of set systems with fixed fiber along any pro-morphism. -/
def setSystemPullback {X Y : ProSSet.{u}} (g : X ⟶ Y) (S : Type u) :
    setSystemClasses Y S → setSystemClasses X S :=
  fun x ↦ ⟨(systems (Type u)).map g.op x.val, by
    obtain ⟨_, j, L, h, rfl⟩ := x
    obtain ⟨i, a, ha⟩ := Pro.Hom.exists_stage g j
    exact ⟨i, L.pullback a, fun y ↦ h (a.app (op ⦋0⦌) y),
      (systems_map_stage g ha L).symm⟩⟩

theorem setSystemClassesEquiv_naturality {X Y : Pro.{u + 1, u + 1} PointedSSet.{u}}
    [∀ i : X.I, (X.diagram.obj i).right.IsPreconnected]
    [∀ i : Y.I, (Y.diagram.obj i).right.IsPreconnected]
    (g : X ⟶ Y) (S : Type u) (x : setSystemClasses (unpointed Y) S) :
    setSystemClassesEquiv X S (setSystemPullback ((Pro.map (Under.forget _)).map g) S x) =
      (representationClassesFunctor S).map (π₁.map g).op (setSystemClassesEquiv Y S x) :=
  systemsWithFiberEquiv_naturality g
    ⟨x.val, (Set.ext_iff.mp (setSystemClasses_eq Y S) _).mp x.property⟩

end ProSSet

namespace PointedBase

variable {P : PointFamily.{u}} {i : P.ι} {X Y : PointedBase P i}
  [(components.obj X.right.obj).IsConnected] [(components.obj Y.right.obj).IsConnected]

theorem setSystemClassesEquiv_naturality (g : X ⟶ Y) (S : Type u)
    (x : ProSSet.setSystemClasses (EtaleHomotopy.etaleType Y.right) S) :
    setSystemClassesEquiv X S
      (ProSSet.setSystemPullback (EtaleHomotopy.etaleTypeMap g.right) S x) =
      (ProSSet.representationClassesFunctor S).map
        (ProSSet.π₁.map (etaleTypeMap g)).op (setSystemClassesEquiv Y S x) := by
  have := stage_preconnected X
  have := stage_preconnected Y
  exact ProSSet.setSystemClassesEquiv_naturality (etaleTypeMap g) S x

end PointedBase

end EtaleHomotopy
