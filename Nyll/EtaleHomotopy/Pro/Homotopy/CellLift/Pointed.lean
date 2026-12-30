/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Extension
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Transport

/-!
# Relative cell lifting at one basepoint

On path-connected spaces both homotopy group tests can be made
at a single point in the source and its image in the middle space.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.CellLift

open Cell

variable {A B C D E F : TopCat.{u}} [PathConnectedSpace A] [PathConnectedSpace C]

/-- Solve a relative lifting problem through two commutative squares
using only homotopy groups at the chosen point and its images. -/
theorem extend_of_point (n : ℕ) (u : A ⟶ B) (v : C ⟶ D) (w : E ⟶ F)
    (α : A ⟶ C) (β : B ⟶ D) (γ : C ⟶ E) (δ : D ⟶ F)
    (hu : u ≫ β = α ≫ v) (hv : v ≫ δ = γ ≫ w) (x : A)
    (ker : ∀ [NeZero n], (Higher.map (Fin n) u.hom (x := x) rfl).ker ≤
      (Higher.map (Fin n) α.hom (x := x) rfl).ker)
    (im : ∀ p : HomotopyGroup (Fin (n + 1)) D (v (α x)),
      ∃ q : HomotopyGroup (Fin (n + 1)) E (γ (α x)),
        Higher.map _ δ.hom (ConcreteCategory.congr_hom hv (α x)) p = Higher.map _ w.hom rfl q)
    (h : shell (n + 1) ⟶ A) (k : ambient (n + 1) ⟶ B) (hk : inclusion _ ≫ k = h ≫ u) :
    ∃ l : ambient (n + 1) ⟶ E, inclusion _ ≫ l = h ≫ α ≫ γ ∧
      (l ≫ w).hom.HomotopicRel (k ≫ β ≫ δ).hom (Set.range (inclusion _)) := by
  refine extend n u v w α β γ δ hu hv ?_ ?_ h k hk
  · intro y _
    exact kernel_along (Fin n) u α (PathConnectedSpace.joined x y).somePath ker
  · intro y
    exact image_along (Fin (n + 1)) v w γ δ hv (PathConnectedSpace.joined (α x) y).somePath im

end EtaleHomotopy.CellLift
