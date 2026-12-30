/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Paths

/-!
# Extending the adjusted target map

A strict lift into the mapping path space gives the required target
homotopy on the new skeleton. By homotopy extension this prescribes
a compatible map on the whole space, unchanged on the old skeleton.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CellLift

variable {P Q E F : TopCat.{u}} {p : P ⟶ Q} {w : E ⟶ F} {α : P ⟶ E} {β : Q ⟶ F}
  {X Y B : SSet.{u}} {i : X ⟶ Y}

/-- Extend the family of paths to all of the target simplicial set. -/
theorem Strict.global (H : Strict (SSet.toTop.map i) p (Paths.start w)
    (α ≫ Paths.constant w) β) (j : Y ⟶ B) [Mono j] (a : |X| ⟶ P) (b : |B| ⟶ Q)
    (h : SSet.toTop.map i ≫ SSet.toTop.map j ≫ b = a ≫ p) :
    ∃ (c : |Y| ⟶ E) (d : |B| ⟶ F), SSet.toTop.map i ≫ c = a ≫ α ∧
      SSet.toTop.map j ≫ d = c ≫ w ∧
      d.hom.HomotopicRel (b ≫ β).hom (Set.range (SSet.toTop.map i ≫ SSet.toTop.map j)) := by
  obtain ⟨L, hL, hL'⟩ := H _ _ h
  let K := (Paths.track w).comp L.hom
  have hK (y) : K y 0 = (b ≫ β) (SSet.toTop.map j y) :=
    ConcreteCategory.congr_hom hL' y
  obtain ⟨G, hG, hG'⟩ := CW.extend j (Z := F) (b ≫ β).hom K hK
  let d : |B| ⟶ F := TopCat.ofHom ⟨fun z ↦ G z 1, by fun_prop⟩
  refine ⟨L ≫ Paths.point w, d, ?_, ?_, ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun z ↦ G z.2 z.1
    continuous_toFun := by fun_prop
    map_zero_left := hG
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩⟩
  · rw [← Category.assoc, hL, Category.assoc, Category.assoc, Paths.constant_point,
      Category.comp_id]
  · exact ConcreteCategory.hom_ext _ _ fun y ↦
      (DFunLike.congr_fun (hG' y) 1).trans (L y).property
  · rintro t _ ⟨x, rfl⟩
    let y := SSet.toTop.map i x
    have e : K y = ContinuousMap.const I (w (α (a x))) :=
      congrArg (Paths.track w) (ConcreteCategory.congr_hom hL x)
    exact (DFunLike.congr_fun ((hG' y).trans e) t).trans
      ((DFunLike.congr_fun e 0).symm.trans (hK y))

end EtaleHomotopy.CellLift
