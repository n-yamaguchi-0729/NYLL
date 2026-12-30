/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Pointed

/-!
# Relative cell lifting conditions

A pair of horizontal maps is specified by its effect on lifting
problems against individual boundary inclusions. A one-step solution
is allowed to commute up to homotopy relative to the boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.CellLift

open Cell

variable {P Q C D E F : TopCat.{u}}

/-- Relative lifting through a square in the given cell dimension. -/
def CanLift (n : ℕ) (p : P ⟶ Q) (w : E ⟶ F) (α : P ⟶ E) (β : Q ⟶ F) : Prop :=
  ∀ (h : shell n ⟶ P) (k : ambient n ⟶ Q), inclusion n ≫ k = h ≫ p →
    ∃ l : ambient n ⟶ E, inclusion n ≫ l = h ≫ α ∧
      (l ≫ w).hom.HomotopicRel (k ≫ β).hom (Set.range (inclusion n))

/-- Lifting vertices only requires points upstairs and paths downstairs. -/
theorem canLift_zero [Nonempty E] [PathConnectedSpace F] (p : P ⟶ Q) (w : E ⟶ F)
    (α : P ⟶ E) (β : Q ⟶ F) : CanLift 0 p w α β := by
  intro h k _
  let e := Classical.arbitrary E
  let z := (coords.{u} 0).symm (Convexity.StdSimplex.single 0)
  let r := (PathConnectedSpace.joined (w e) ((k ≫ β) z)).somePath
  refine ⟨TopCat.ofHom (ContinuousMap.const _ e),
    ConcreteCategory.hom_ext _ _ (fun a ↦ (empty_shell_zero.false a).elim), ⟨{
      toFun := fun a ↦ r a.1
      continuous_toFun := r.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ r.source
      map_one_left := fun x ↦ r.target.trans (congrArg (k ≫ β)
        ((coords 0).injective (Subsingleton.elim _ _)))
      prop' := ?_ }⟩⟩
  rintro _ _ ⟨a, _⟩
  exact (empty_shell_zero.false a).elim

/-- A pair of squares gives the lifting condition in positive dimensions
when its two maps satisfy the kernel and image tests at the chosen point. -/
theorem canLift_succ [PathConnectedSpace P] [PathConnectedSpace C] (n : ℕ)
    (p : P ⟶ Q) (v : C ⟶ D) (w : E ⟶ F)
    (α : P ⟶ C) (β : Q ⟶ D) (γ : C ⟶ E) (δ : D ⟶ F)
    (hu : p ≫ β = α ≫ v) (hv : v ≫ δ = γ ≫ w) (x : P)
    (ker : ∀ [NeZero n], (Higher.map (Fin n) p.hom (x := x) rfl).ker ≤
      (Higher.map (Fin n) α.hom (x := x) rfl).ker)
    (im : ∀ a : HomotopyGroup (Fin (n + 1)) D (v (α x)),
      ∃ q : HomotopyGroup (Fin (n + 1)) E (γ (α x)),
        Higher.map _ δ.hom (ConcreteCategory.congr_hom hv (α x)) a = Higher.map _ w.hom rfl q) :
    CanLift (n + 1) p w (α ≫ γ) (β ≫ δ) :=
  extend_of_point n p v w α β γ δ hu hv x (@ker) im

end EtaleHomotopy.CellLift
