/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.FirstQuadrant

/-!
# Internal groups on arbitrary pages

The internal group on page `t+1` is a quotient of the original
one by the kernel of `t` successive internal maps. These quotients
stabilize when the maps have crossed the vertical axis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

noncomputable section

variable (C : ExactCouple.{u} 1)

/-- The surjection from the internal group on the original page to
the group after `t` derivations. -/
def internal : ∀ (t : ℕ) (x : Grade), C.D x →+ (C.iterate t).D x
  | 0, _ => AddMonoidHom.id _
  | t + 1, x => ((C.iterate t).toDerivedD x).comp (internal t x)

theorem internal_surjective (t : ℕ) (x : Grade) : Function.Surjective (C.internal t x) := by
  induction t with
  | zero => exact Function.surjective_id
  | succ t ih => exact ((C.iterate t).toDerivedD_surjective x).comp ih

theorem internal_i (t : ℕ) {x y : Grade} (e : lower x = y) (a : C.D x) :
    (C.iterate t).i e (C.internal t x a) = C.internal t y (C.i e a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ((C.iterate t).derivedI_toDerivedD e (C.internal t x a)).trans
      (congrArg ((C.iterate t).toDerivedD y) ih)

theorem internal_succ_zero (t : ℕ) {x y : Grade} (e : lower x = y) (a : C.D x) :
    C.internal (t + 1) x a = 0 ↔ C.internal t y (C.i e a) = 0 := by
  rw [← internal_i]
  exact (C.iterate t).toDerivedD_eq_zero e _

variable {C}

/-- Left of the vertical axis the internal groups remain unchanged. -/
theorem FirstQuadrant.internal_zero (h : C.FirstQuadrant) (t : ℕ)
    (x : Grade) (hx : x.1 ≤ 0) (a : C.D x) :
    C.internal t x a = 0 ↔ a = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hl : (lower x).1 ≤ 0 := by unfold lower; dsimp only; omega
    rw [internal_succ_zero C t rfl, ih _ hl]
    exact ⟨fun hh ↦ h.injective_i rfl hx (hh.trans (map_zero _).symm), by
      rintro rfl
      exact map_zero _⟩

end

end ExactCouple

end EtaleHomotopy
