/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Frames.FrameLinearCombination
public import Nyll.SchemeTheory.Modules.Frames.FrameDescent
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality

/-! # Descent of spanning sections on nonvanishing opens -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- A spanning family after a surjective pullback supplies frame opens downstairs. -/
theorem exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective
    {X X' : Scheme.{u}} (c : X' ⟶ X) [Surjective c]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) {N : ℕ} (σ : Fin (N + 1) → Γ(L, ⊤))
    (σ' : Fin (N + 1) → Γ((Scheme.Modules.pullback c).obj L, ⊤))
    (hσ' : ∀ l, σ' l = (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app L).app ⊤) (σ l))
    {M : ℕ} (ρ : Fin (M + 1) → Γ((Scheme.Modules.pullback c).obj L, ⊤))
    (U' : Fin (M + 1) → X'.Opens) (hU' : iSup U' = ⊤)
    (hframe' : ∀ (j : Fin (M + 1)) (V' : X'.Opens), V' ≤ U' j →
      Function.Bijective fun g : Γ(X', V') =>
        g • (((Scheme.Modules.pullback c).obj L).presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (ρ j) :
          Γ((Scheme.Modules.pullback c).obj L, V')))
    (hspan : ∀ j : Fin (M + 1), ∃ a : Fin (N + 1) → Γ(X', ⊤), ρ j = ∑ l, a l • σ' l) :
    ∃ U : Fin (N + 1) → X.Opens, iSup U = ⊤ ∧
      ∀ (l : Fin (N + 1)) (V : X.Opens), V ≤ U l →
        Function.Bijective fun g : Γ(X, V) => g • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ
          l) : Γ(L, V)) := by
  choose U basis lift using fun l => hL.exists_frame_open_pullback c (σ l)
  refine ⟨U, top_unique ?_, fun l _ i => basis l le_top i⟩
  intro x _
  obtain ⟨y, rfl⟩ := c.surjective x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ i, U' i by rw [hU']; trivial)
  obtain ⟨a, ha⟩ := hspan j
  have generator : IsFrameOn (∑ l, a l • σ' l) (U' j) := by
    rw [← ha]
    exact fun W _ i => hframe' j W i
  obtain ⟨l, V, hy, hv⟩ := exists_frame_of_frame_sum_smul ((Modules.pullback c).obj L) a σ' y
    ⟨U' j, hj, fun _ i => generator le_top i⟩
  have frame : IsFrameOn (σ' l) V := fun W _ i => hv W i
  rw [hσ' l] at frame
  exact Opens.mem_iSup.mpr ⟨l, lift l V frame hy⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
