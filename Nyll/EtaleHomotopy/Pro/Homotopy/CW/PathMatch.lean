/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Equivalence

/-!
# Comparing paths with propositionally equal endpoints

Mapping a path around two sides of a commuting square generally changes
the endpoint expressions. The relation below includes these endpoint
identifications and a homotopy relative to the common endpoints.
-/

@[expose] public section

noncomputable section

open ContinuousMap

namespace EtaleHomotopy.CW

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y x' y' x'' y'' : X}

/-- Agreement of relative path classes with endpoint identifications. -/
def PathMatch (P : Path x y) (Q : Path x' y') : Prop :=
  ∃ (hx : x = x') (hy : y = y'), P.Homotopic (Q.cast hx hy)

namespace PathMatch

variable {P : Path x y} {Q : Path x' y'} {R : Path x'' y''}

theorem of_pointwise (h : ∀ t, P t = Q t) : PathMatch P Q := by
  have hx := P.source.symm.trans ((h 0).trans Q.source)
  have hy := P.target.symm.trans ((h 1).trans Q.target)
  refine ⟨hx, hy, ?_⟩
  rw [show Q.cast hx hy = P from Path.ext (funext fun t ↦ (h t).symm)]

theorem symm (h : PathMatch P Q) : PathMatch Q P := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨rfl, rfl, h.symm⟩

theorem trans (h : PathMatch P Q) (h' : PathMatch Q R) : PathMatch P R := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  exact ⟨rfl, rfl, h.trans h'⟩

theorem map (h : PathMatch P Q) (f : C(X, Y)) :
    PathMatch (P.map f.continuous) (Q.map f.continuous) := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact ⟨rfl, rfl, h.map f⟩

theorem cast (h : PathMatch P Q) (hx : x = x') (hy : y = y') :
    P.Homotopic (Q.cast hx hy) := by
  obtain ⟨_, _, h⟩ := h
  exact h

theorem reflect {f : C(X, Y)} (hf : EquivMap f) (hx : x = x') (hy : y = y')
    (h : PathMatch (P.map f.continuous) (Q.map f.continuous)) : PathMatch P Q := by
  subst x' y'
  exact ⟨rfl, rfl, hf.reflect_paths (h.cast rfl rfl)⟩

end PathMatch

/-- Descent of a relative path class with specified endpoint identifications. -/
theorem EquivMap.matching_path {f : C(X, Y)} (hf : EquivMap f) {a b : Y}
    (P : Path a b) (ha : a = f x) (hb : b = f y) :
    ∃ Q : Path x y, PathMatch (Q.map f.continuous) P := by
  obtain ⟨Q, hQ⟩ := hf.lift_path x y (P.cast ha.symm hb.symm)
  exact ⟨Q, ha.symm, hb.symm, hQ⟩

end EtaleHomotopy.CW
