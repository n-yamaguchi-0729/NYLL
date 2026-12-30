/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Coskeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Extending a relative skeletal lift to a coskeleton

The relative skeleton obtained by adjoining the cells of dimension
at most `n` contains all simplices in the truncation at `n`.
An extension into the coskeleton therefore exists uniquely.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton

/-- Including the relative skeleton induces an isomorphism on the
corresponding truncation. -/
theorem truncation_skeleton {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ) :
    IsIso ((SSet.truncation n).map (SSet.skeletonOfMono i (n + 1)).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨m⟩, hm⟩⟩
  apply isIso_iff_bijective _ |>.mpr
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun y ↦ ⟨⟨y, ?_⟩, rfl⟩⟩
  change y ∈ (SSet.skeletonOfMono i (n + 1)).obj (op ⦋m⦌)
  rw [SSet.skeletonOfMono_obj_eq_top i (show m < n + 1 from Nat.lt_succ_of_le hm)]
  exact Set.mem_univ _

variable {A B X Y : PointedSSet.{u}}

/-- A strict lift on the relative skeleton has a unique extension
into the pointed coskeleton satisfying the same two triangles. -/
theorem extend_skeleton (i : A ⟶ B) (j : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
    (n : ℕ) (c : (SSet.skeletonOfMono i.right (n + 1) : SSet) ⟶ X.right)
    (hc : SSet.Subcomplex.lift i.right (show SSet.Subcomplex.range i.right ≤
      SSet.skeletonOfMono i.right (n + 1) from le_sup_left) ≫ c = a.right)
    (e : (SSet.skeletonOfMono i.right (n + 1)).ι ≫ b.right = c ≫ j.right) :
    ∃ m : B ⟶ (pointed n).obj X, i ≫ m = a ≫ (pointedUnit n).app X ∧
      m ≫ (pointed n).map j = b ≫ (pointedUnit n).app Y := by
  let S := SSet.skeletonOfMono i.right (n + 1)
  have : IsIso ((SSet.truncation n).map S.ι) := truncation_skeleton i.right n
  let f := extend n S.ι (c ≫ (unit n).app X.right)
  have h : S.ι ≫ f = c ≫ (unit n).app X.right := comp_extend _ _ _
  have hi : i.right ≫ f = a.right ≫ (unit n).app X.right := by
    have ht : SSet.Subcomplex.range i.right ≤ S := le_sup_left
    calc
      _ = (SSet.Subcomplex.lift i.right ht ≫ S.ι) ≫ f := by rw [SSet.Subcomplex.lift_ι]
      _ = _ := by rw [Category.assoc, h, ← Category.assoc, hc]
  have hf : B.hom ≫ f = ((pointed n).obj X).hom := by
    rw [← Under.w i, Category.assoc, hi, ← Category.assoc, Under.w a]
    rfl
  refine ⟨Under.homMk f hf, Under.UnderMorphism.ext hi, Under.UnderMorphism.ext ?_⟩
  change f ≫ (SSet.cosk n).map j.right = b.right ≫ (unit n).app Y.right
  apply Coskeleton.hom_ext n S.ι
  rw [← Category.assoc, h, Category.assoc, ← (unit n).naturality, ← Category.assoc S.ι, e]
  exact (Category.assoc _ _ _).symm

end EtaleHomotopy.Whitehead
