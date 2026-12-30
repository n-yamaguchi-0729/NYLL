/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderFaces

/-!
# Gluing a map on the wall and both ends

For a simplicial monomorphism, a map on the wall and two maps on the
ends determine a unique map on their union when the two endpoint
conditions hold.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeCylinder

variable {A X Y : SSet.{u}} (i : A ⟶ X) [Mono i]
  (u v : X ⟶ Y) (H : A ⊗ Δ[1] ⟶ Y)
  (h₀ : SSet.ι₀ ≫ H = i ≫ u) (h₁ : SSet.ι₁ ≫ H = i ≫ v)

include h₀ h₁ in
private theorem exists_value (m : SimplexCategoryᵒᵖ) (x : (side i).toSSet.obj m) :
    ∃ y : Y.obj m, (∀ z, (wall i).app m z = x → y = H.app m z) ∧
      (∀ t, (side₀ i).app m t = x → y = u.app m t) ∧
      (∀ t, (side₁ i).app m t = x → y = v.app m t) := by
  have hi : Function.Injective (i.app m) := (mono_iff_injective _).mp inferInstance
  have hw : Function.Injective ((wall i).app m) := by
    intro p q h
    exact Prod.ext (hi (congrArg (fun z ↦ z.val.1) h)) (congrArg (fun z ↦ z.val.2) h)
  have h₀' (z : (A ⊗ Δ[1]).obj m) (t : X.obj m)
      (e : (wall i).app m z = (side₀ i).app m t) : H.app m z = u.app m t := by
    have p : z = SSet.ι₀.app m z.1 := Prod.ext rfl (congrArg (fun k ↦ k.val.2) e)
    have q : i.app m z.1 = t := congrArg (fun k ↦ k.val.1) e
    exact (congrArg (H.app m) p).trans
      ((congrArg (fun f : A ⟶ Y ↦ f.app m z.1) h₀).trans (congrArg (u.app m) q))
  have h₁' (z : (A ⊗ Δ[1]).obj m) (t : X.obj m)
      (e : (wall i).app m z = (side₁ i).app m t) : H.app m z = v.app m t := by
    have p : z = SSet.ι₁.app m z.1 := Prod.ext rfl (congrArg (fun k ↦ k.val.2) e)
    have q : i.app m z.1 = t := congrArg (fun k ↦ k.val.1) e
    exact (congrArg (H.app m) p).trans
      ((congrArg (fun f : A ⟶ Y ↦ f.app m z.1) h₁).trans (congrArg (v.app m) q))
  have hne (p q : X.obj m) : (side₀ i).app m p ≠ (side₁ i).app m q := by
    intro e
    have h : (0 : Fin 2) = 1 := congrArg
      (fun z : (side i).toSSet.obj m ↦ SSet.stdSimplex.asOrderHom (n := 1) (m := m) z.val.2 0) e
    exact (by decide : (0 : Fin 2) ≠ 1) h
  rcases side_cases i x with ⟨z, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨H.app m z, fun z' e ↦ congrArg (H.app m) (hw e.symm),
      fun t e ↦ h₀' z t e.symm, fun t e ↦ h₁' z t e.symm⟩
  · exact ⟨u.app m p, fun z e ↦ (h₀' z p e).symm,
      fun t e ↦ congrArg (u.app m) (congrArg (fun k ↦ k.val.1) e.symm),
      fun t e ↦ (hne p t e.symm).elim⟩
  · exact ⟨v.app m q, fun z e ↦ (h₁' z q e).symm,
      fun t e ↦ (hne t q e).elim,
      fun t e ↦ congrArg (v.app m) (congrArg (fun k ↦ k.val.1) e.symm)⟩

include h₀ h₁ in
theorem exists_desc :
    ∃ d : (side i).toSSet ⟶ Y, wall i ≫ d = H ∧ side₀ i ≫ d = u ∧ side₁ i ≫ d = v := by
  choose d hd using exists_value i u v H h₀ h₁
  have hw (m) (z) : d m ((wall i).app m z) = H.app m z := (hd m _).1 z rfl
  have h₀' (m) (t) : d m ((side₀ i).app m t) = u.app m t := (hd m _).2.1 t rfl
  have h₁' (m) (t) : d m ((side₁ i).app m t) = v.app m t := (hd m _).2.2 t rfl
  let D : (side i).toSSet ⟶ Y :=
    { app := fun m ↦ TypeCat.ofHom (d m)
      naturality := by
        intro m n f
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        change d n ((side i).toSSet.map f x) = Y.map f (d m x)
        rcases side_cases i x with ⟨z, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩
        · rw [← (wall i).naturality_apply, hw, hw]
          exact H.naturality_apply f z
        · rw [← (side₀ i).naturality_apply, h₀', h₀']
          exact u.naturality_apply f p
        · rw [← (side₁ i).naturality_apply, h₁', h₁']
          exact v.naturality_apply f q }
  exact ⟨D, SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ (hw _),
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ (h₀' _),
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ (h₁' _)⟩

/-- Glue a homotopy on the subspace and its two extensions on the ends. -/
def desc : (side i).toSSet ⟶ Y := (exists_desc i u v H h₀ h₁).choose

@[reassoc]
theorem wall_desc : wall i ≫ desc i u v H h₀ h₁ = H :=
  (exists_desc i u v H h₀ h₁).choose_spec.1

@[reassoc]
theorem side₀_desc : side₀ i ≫ desc i u v H h₀ h₁ = u :=
  (exists_desc i u v H h₀ h₁).choose_spec.2.1

@[reassoc]
theorem side₁_desc : side₁ i ≫ desc i u v H h₀ h₁ = v :=
  (exists_desc i u v H h₀ h₁).choose_spec.2.2

end EtaleHomotopy.RelativeCylinder
