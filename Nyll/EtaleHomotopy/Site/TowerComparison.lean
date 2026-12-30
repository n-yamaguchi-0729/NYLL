/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExactTower
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Comparing resolutions through an exact functor

A comparison maps the terms of the second resolution to the image of
the first. Exactness of the functor gives compatible maps of cycles
and short exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

namespace ExactTower

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- A comparison of two towers across a functor, contravariant in the terms. -/
structure Comparison (P : ExactTower A) (Q : ExactTower B) (L : A ⥤ B) where
  /-- Maps on the terms. -/
  app : ∀ n, Q.obj n ⟶ L.obj (P.obj n)
  /-- Compatibility with the differentials, including the augmentations. -/
  comm : ∀ n, Q.d n ≫ app n = app (n + 1) ≫ L.map (P.d n)

namespace Comparison

noncomputable section

variable {P : ExactTower A} {Q : ExactTower B} {L : A ⥤ B}
  [L.Additive] [PreservesFiniteLimits L] (a : Comparison P Q L)

/-- The induced comparison of cycles. -/
def cycles : ∀ p, Q.cycles p ⟶ L.obj (P.cycles p)
  | 0 => a.app 0
  | p + 1 =>
    kernel.map (Q.d p) (L.map (P.d p)) (a.app (p + 1)) (a.app p) (a.comm p) ≫
      (PreservesKernel.iso L (P.d p)).inv

@[reassoc]
theorem cycles_inclusion (p : ℕ) :
    a.cycles p ≫ L.map (P.inclusion p) = Q.inclusion p ≫ a.app p := by
  cases p with
  | zero =>
    change _ ≫ L.map (𝟙 (P.obj 0)) = 𝟙 _ ≫ _
    erw [L.map_id, Category.comp_id, Category.id_comp]
    rfl
  | succ p =>
    change (_ ≫ (PreservesKernel.iso L (P.d p)).inv) ≫ L.map (kernel.ι (P.d p)) = _
    erw [Category.assoc, PreservesKernel.iso_inv_ι]
    exact kernel.lift_ι _ _ _

@[reassoc]
theorem projection_cycles (p : ℕ) :
    Q.projection p ≫ a.cycles p = a.app (p + 1) ≫ L.map (P.projection p) := by
  rw [← cancel_mono (L.map (P.inclusion p)), Category.assoc, cycles_inclusion,
    ← Category.assoc, projection_inclusion, a.comm, Category.assoc,
    ← L.map_comp, projection_inclusion]

/-- The resulting map between short exact sequences. -/
def sequence (p : ℕ) : Q.sequence p ⟶ (P.sequence p).map L where
  τ₁ := a.cycles (p + 1)
  τ₂ := a.app (p + 1)
  τ₃ := a.cycles p
  comm₁₂ := a.cycles_inclusion (p + 1)
  comm₂₃ := (a.projection_cycles p).symm

end

end Comparison

end ExactTower

end EtaleHomotopy
