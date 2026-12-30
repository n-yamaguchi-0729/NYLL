/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Deform
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Boundary
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Image

/-!
# Relative lifting through two squares

The first square kills the boundary obstruction. Deform the problem
along this contraction, solve it for a constant boundary by the
image hypothesis on the next homotopy group, then undo the deformation.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CellLift

open Cell

variable {A B C D E F : TopCat.{u}}

/-- Lifting from a nullhomotopic boundary takes just the image condition. -/
theorem extend_null {m : ℕ} [NeZero m] (v : C ⟶ D) (w : E ⟶ F)
    (γ : C ⟶ E) (δ : D ⟶ F) (hv : v ≫ δ = γ ≫ w)
    (im : ∀ y : C, ∀ p : HomotopyGroup (Fin m) D (v y),
      ∃ q : HomotopyGroup (Fin m) E (γ y),
        Higher.map _ δ.hom (ConcreteCategory.congr_hom hv y) p = Higher.map _ w.hom rfl q)
    (h : shell m ⟶ C) (k : ambient m ⟶ D) (hk : inclusion _ ≫ k = h ≫ v)
    (y : C) (H : h.hom.Homotopy (ContinuousMap.const _ y)) :
    ∃ l : ambient m ⟶ E, inclusion _ ≫ l = h ≫ γ ∧
      (l ≫ w).hom.HomotopicRel (k ≫ δ).hom (Set.range (inclusion m)) := by
  let K := CW.path H
  let J := K.map (continuous_postcomp v.hom)
  have e : k.hom.comp (inclusion m).hom = v.hom.comp h.hom :=
    ContinuousMap.ext fun a ↦ ConcreteCategory.congr_hom hk a
  obtain ⟨g, P, hP⟩ := (CW.restriction (∂Δ[m]).ι D).lift k.hom _ (J.cast e rfl)
  have hp (t a) : P t (inclusion m a) = v (K t a) :=
    DFunLike.congr_fun (hP t) a
  have hg (a) : g (inclusion m a) = v y :=
    (DFunLike.congr_fun P.target.symm _).trans ((hp 1 a).trans
      (congrArg v (DFunLike.congr_fun K.target a)))
  obtain ⟨l, hl, hr⟩ := image_disk δ.hom w.hom (v y) (γ y)
    (ConcreteCategory.congr_hom hv y) (im y) g hg
  obtain ⟨l', hl', hr'⟩ := deform (∂Δ[m]).ι w
    (K.map (continuous_postcomp γ.hom)) (P.map (continuous_postcomp δ.hom))
    (fun t a ↦ (congrArg δ (hp t a)).trans (ConcreteCategory.congr_hom hv (K t a))) l hl hr
  exact ⟨TopCat.ofHom l', ConcreteCategory.hom_ext _ _ hl', hr'⟩

variable [PathConnectedSpace C]

/-- Lift the cell through two commutative squares, with the target
homotopy relative to the prescribed boundary. In dimension one,
path connectedness replaces the kernel condition. -/
theorem extend (n : ℕ) (u : A ⟶ B) (v : C ⟶ D) (w : E ⟶ F)
    (α : A ⟶ C) (β : B ⟶ D) (γ : C ⟶ E) (δ : D ⟶ F)
    (hu : u ≫ β = α ≫ v) (hv : v ≫ δ = γ ≫ w)
    (ker : ∀ x : A, ∀ [NeZero n], (Higher.map (Fin n) u.hom (x := x) rfl).ker ≤
      (Higher.map (Fin n) α.hom (x := x) rfl).ker)
    (im : ∀ y : C, ∀ p : HomotopyGroup (Fin (n + 1)) D (v y),
      ∃ q : HomotopyGroup (Fin (n + 1)) E (γ y),
        Higher.map _ δ.hom (ConcreteCategory.congr_hom hv y) p = Higher.map _ w.hom rfl q)
    (h : shell (n + 1) ⟶ A) (k : ambient (n + 1) ⟶ B) (hk : inclusion _ ≫ k = h ≫ u) :
    ∃ l : ambient (n + 1) ⟶ E, inclusion _ ≫ l = h ≫ α ≫ γ ∧
      (l ≫ w).hom.HomotopicRel (k ≫ β ≫ δ).hom (Set.range (inclusion _)) := by
  obtain ⟨y, ⟨H⟩⟩ := null_boundary u α ker h k hk
  have e : inclusion _ ≫ k ≫ β = (h ≫ α) ≫ v := by
    rw [← Category.assoc, hk, Category.assoc, hu, Category.assoc]
  rw [← Category.assoc h, ← Category.assoc k]
  exact extend_null v w γ δ hv im _ _ e y H

end EtaleHomotopy.CellLift
