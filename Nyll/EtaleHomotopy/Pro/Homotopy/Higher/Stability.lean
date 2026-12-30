/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Finite
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Criterion

/-!
# Homotopy groups depend on a finite skeleton

A map bijective through simplicial degree `n + 1` induces an isomorphism
on the `n`th homotopy group. Apply this to the ordinary coskeleton unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Higher

open Cell

variable {n : ℕ} [NeZero n]

private theorem bijective_square {X Y A B : TopCat.{u}} (i : A ⟶ X) (j : B ⟶ Y)
    (g : A ⟶ B) (f : X ⟶ Y) (h : i ≫ f = g ≫ j) [IsIso g]
    (x : A) {x' : X} {y : Y} (hx : i x = x') (e : f x' = y)
    (hi : Function.Bijective (map (Fin n) i.hom (x := x) rfl))
    (hj : Function.Bijective (map (Fin n) j.hom (x := g x) rfl)) :
    Function.Bijective (map (Fin n) f.hom e) := by
  subst x'
  have hg : Function.Bijective (map (Fin n) g.hom (x := x) rfl) :=
    bijective_map_equiv (Fin n) (TopCat.homeoOfIso (asIso g)).toHomotopyEquiv x
  have e' : j (g x) = y := (ConcreteCategory.congr_hom h x).symm.trans e
  have hj' : Function.Bijective (map (Fin n) j.hom e') := by
    clear e
    subst y
    exact hj
  apply (hi.of_comp_iff _).mp
  have he : (map (Fin n) f.hom e).comp (map (Fin n) i.hom (x := x) rfl) =
      (map (Fin n) j.hom e').comp (map (Fin n) g.hom (x := x) rfl) := by
    rw [← map_comp, ← map_comp]
    exact map_congr _ (congrArg TopCat.Hom.hom h)
  rw [← MonoidHom.coe_comp, he]
  exact hj'.comp hg

/-- The marked point lies in every positive stage of the skeletal filtration. -/
theorem point_mem_stage (X : PointedSSet.{u}) {m : ℕ} (hm : 0 < m) :
    point X ∈ Set.range (SSet.toTop.map (stageIn X.right m)) := by
  let a : Δ[0] ⟶ stage X.right m :=
    SSet.yonedaEquiv.symm ⟨baseVertex X, stage_mem _ hm⟩
  have h : a ≫ stageIn X.right m = X.hom := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact congrArg ((stageIn X.right m).app _) (SSet.yonedaEquiv.apply_symm_apply _)
  refine ⟨SSet.toTop.map a default, ?_⟩
  have e := (SSet.toTop.map_comp a (stageIn X.right m)).symm
  rw [h] at e
  exact congrArg (fun k : |(Δ[0] : SSet.{u})| ⟶ |X.right| ↦ k default) e

/-- Isomorphism of low-dimensional simplices implies isomorphism on homotopy groups. -/
theorem isIso_of_low_degrees {X Y : PointedSSet.{u}} (f : X ⟶ Y)
    (h : ∀ d, d ≤ n + 1 → IsIso (f.right.app (op ⦋d⦌))) :
    IsIso ((realizedπ n).map f) := by
  let m := n + 2
  have : IsIso (stageMap f.right m) := isIso_stageMap _ fun d hd ↦
    (CategoryTheory.isIso_iff_bijective _).mp (h d (Nat.le_of_lt_succ hd))
  have hs := stageMap_in f.right m
  have e := SSet.toTop.congr_map hs.symm
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at e
  obtain ⟨x, hx⟩ := point_mem_stage X (m := m) (by unfold m; omega)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (map (Fin n) (SSet.toTop.map f.right).hom (map_point f))
  exact bijective_square _ _ _ _ e x hx (map_point f)
      (bijective_map_stageIn X.right (Nat.lt_succ_self _) x)
      (bijective_map_stageIn Y.right (Nat.lt_succ_self _) _)

end EtaleHomotopy.Higher
