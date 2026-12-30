/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.CoupleSpectralSequence

/-!
# Passage of support conditions to higher pages

Our exact couples extend the internal groups constantly to the
left. Internal groups vanish below the horizontal axis, and page
groups vanish off the first quadrant.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

variable {r : ℤ} {C : ExactCouple.{u} r}

/-- Support conditions for first quadrant convergence. -/
structure FirstQuadrant (C : ExactCouple.{u} r) : Prop where
  /-- No negative rows in the internal groups. -/
  D : ∀ x : Grade, x.2 < 0 → Subsingleton (C.D x)
  /-- Only the first quadrant can contribute to the page. -/
  E : ∀ x : Grade, x.1 < 0 ∨ x.2 < 0 → Subsingleton (C.E x)

/-- The support conditions pass from a couple to its derived couple. -/
theorem FirstQuadrant.derived (h : C.FirstQuadrant) : C.derived.FirstQuadrant where
  D x hx := by
    have := h.D x hx
    exact (C.toDerivedD_surjective x).subsingleton
  E x hx := by
    have : Subsingleton (C.page.X x) := h.E x hx
    have : Subsingleton (C.page.cycles x) :=
      ((AddCommGrpCat.mono_iff_injective (C.page.iCycles x)).mp inferInstance).subsingleton
    exact (C.homologyπ_surjective x).subsingleton

variable {C : ExactCouple.{u} 1}

/-- All iterates are supported in the same range. -/
theorem FirstQuadrant.iterate (h : C.FirstQuadrant) (t : ℕ) :
    (C.iterate t).FirstQuadrant := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.derived

/-- The spectral sequence is supported in the first quadrant. -/
theorem FirstQuadrant.isZero (h : C.FirstQuadrant) (r : ℤ) (hr : 1 ≤ r)
    (x : Grade) (hx : x.1 < 0 ∨ x.2 < 0) :
    IsZero ((C.spectralSequence.page r hr).X x) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = (t : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
  rw [page_nat]
  have := (h.iterate t).E x hx
  apply (IsZero.iff_id_eq_zero _).mpr
  exact ConcreteCategory.hom_ext _ _ (fun _ ↦ Subsingleton.elim _ _)

/-- The internal maps of the first couple are injective at and to
the left of the vertical axis. -/
theorem FirstQuadrant.injective_i (h : C.FirstQuadrant) {x y : Grade}
    (e : lower x = y) (hx : x.1 ≤ 0) : Function.Injective (C.i e) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have := h.E (prev 1 x) (Or.inl (by simp only [prev, Prod.fst_sub]; omega))
  obtain ⟨b, rfl⟩ := (C.ki (next_prev 1 x) e a).mp ha
  rw [Subsingleton.elim b 0, map_zero]

end ExactCouple

end EtaleHomotopy
