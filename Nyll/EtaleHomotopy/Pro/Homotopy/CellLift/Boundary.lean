/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Homeomorphism
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Kernel

/-!
# The boundary obstruction for a realized simplex

The homeomorphism with the cubical pair reduces this obstruction to
the kernel criterion for the boundary of a cube.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace EtaleHomotopy.CellLift

open Cell

variable {A B C : TopCat.{u}} [PathConnectedSpace C]

/-- If the given boundary fills after `u`, it contracts after `α`. -/
theorem null_boundary {n : ℕ} (u : A ⟶ B) (α : A ⟶ C)
    (ker : ∀ x : A, ∀ [NeZero n], (Higher.map (Fin n) u.hom (x := x) rfl).ker ≤
      (Higher.map (Fin n) α.hom (x := x) rfl).ker)
    (h : shell (n + 1) ⟶ A) (k : ambient (n + 1) ⟶ B) (hk : inclusion _ ≫ k = h ≫ u) :
    ∃ y : C, (h ≫ α).hom.Homotopic (ContinuousMap.const _ y) := by
  let e := boundary.{u} (n + 1)
  let h' := h.hom.comp e.toContinuousMap
  let k' := k.hom.comp (disk (n + 1)).toContinuousMap
  have hk' (z : Surface n) : k' z.val = u (h' z) :=
    (congrArg k (boundary_spec z).symm).trans (ConcreteCategory.congr_hom hk _)
  have H := kernel_surface u.hom α.hom ker h' k' hk'
  have hh : (α.hom.comp h').comp e.symm.toContinuousMap = (h ≫ α).hom :=
    ContinuousMap.ext fun a ↦ congrArg (h ≫ α) (e.apply_symm_apply a)
  refine ⟨α (h' (Surface.origin n)), ?_⟩
  rw [← hh]
  exact H.comp (Homotopic.refl e.symm.toContinuousMap)

end EtaleHomotopy.CellLift
