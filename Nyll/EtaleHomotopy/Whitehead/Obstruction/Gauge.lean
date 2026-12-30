/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClassification
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Descent

/-!
# Strict extension and uniqueness for edge cocycles

A change of frame extends along an inclusion on vertices. On a
preconnected space, its value at a single vertex determines it.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}} {c d : EdgeCocycle G X}

theorem Intertwines.ext [X.IsPreconnected] {a b : X _⦋0⦌ → G}
    (ha : c.Intertwines d a) (hb : c.Intertwines d b)
    {x : X _⦋0⦌} (h : a x = b x) : a = b := by
  let p : X.π₀ → Prop := SSet.π₀.lift (fun y ↦ a y = b y) fun y z e ↦ by
    have hy := ha e.edge
    have hz := hb e.edge
    rw [e.src_eq, e.tgt_eq] at hy hz
    apply propext
    constructor
    · intro eq
      exact mul_right_cancel (hy.symm.trans ((congrArg (d.c e.edge * ·) eq).trans hz))
    · intro eq
      exact mul_left_cancel (hy.trans ((congrArg (· * c.c e.edge) eq).trans hz.symm))
  funext y
  exact Eq.mp (congrArg p (Subsingleton.elim (SSet.π₀.mk x) (SSet.π₀.mk y))) h

theorem exists_exact_restriction (i : X ⟶ Y) [Mono i] {e : EdgeCocycle G Y}
    (x : X _⦋0⦌) (h : (e.pullback i).Gauge c x) :
    ∃ b : EdgeCocycle G Y, b.pullback i = c := by
  obtain ⟨a, _, ha⟩ := h
  have hi : Function.Injective (i.app (op ⦋0⦌)) := (mono_iff_injective _).mp inferInstance
  let b := Function.extend (i.app (op ⦋0⦌)) a 1
  have hb : b ∘ i.app (op ⦋0⦌) = a := funext (hi.extend_apply a 1)
  refine ⟨e.change b, ?_⟩
  rw [change_pullback, hb]
  exact (Intertwines.eq_change ha).symm

end EtaleHomotopy.EdgeCocycle
