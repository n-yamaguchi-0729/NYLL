/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Relative

/-!
# A van Kampen argument for comparisons

Commuting squares satisfying gluing can be compared one piece at a time.
The comparison on their unions follows from relative lifting for cocycles
and unique descent for changes of frame.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle.Comparison

variable {G : Type v} [Group G]
  {A B D P A' B' D' P' : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}
  {α : A ⟶ A'} {β : B ⟶ B'} {γ : D ⟶ D'} {δ : P ⟶ P'}

/-- Descend the restriction of a change of frame along a square. -/
theorem descendSquare (hβ : Comparison G β) (wr : r ≫ δ = β ≫ r')
    {c d : EdgeCocycle G P'} {a : P _⦋0⦌ → G}
    (ha : (c.pullback δ).Intertwines (d.pullback δ) a) :
    ∃! z, (c.pullback r').Intertwines (d.pullback r') z ∧
      restrictLabel 0 β z = restrictLabel 0 r a := by
  apply hβ.descend _ _ (restrictLabel 0 r a)
  rw [← pullback_comp, ← pullback_comp, ← wr]
  exact ha.pullback r

/-- A comparison on each of the three pieces gives a comparison on the unions. -/
theorem of_gluing [Mono t'] (s : CommSq t l r b) (s' : CommSq t' l' r' b')
    (h : Gluing G t l r b) (h' : Gluing G t' l' r' b')
    (wt : t ≫ β = α ≫ t') (wl : l ≫ γ = α ≫ l')
    (wr : r ≫ δ = β ≫ r') (wb : b ≫ δ = γ ≫ b')
    (hα : Comparison G α) (hβ : Comparison G β) (hγ : Comparison G γ) :
    Comparison G δ where
  lift c := by
    obtain ⟨d, v, hv⟩ := hγ.lift (c.pullback b)
    have h₀ := hv.restrict wl
    rw [← pullback_comp, ← s.w, pullback_comp] at h₀
    obtain ⟨e, u, hu, he, eu⟩ := hα.relative hβ wt _ _ _ h₀
    obtain ⟨p, ep, fp⟩ := h'.cocycles.lift e d he
    obtain ⟨a, ea, fa⟩ := h.vertices.lift u v eu
    refine ⟨p, a, h.intertwines ?_ ?_⟩
    · rw [← pullback_comp, wr, pullback_comp, ep, ea]
      exact hu
    · rw [← pullback_comp, wb, pullback_comp, fp, fa]
      exact hv
  descend c d a ha := by
    obtain ⟨u, ⟨hu, eu⟩, uu⟩ := hβ.descendSquare wr ha
    obtain ⟨v, ⟨hv, ev⟩, uv⟩ := hγ.descendSquare wb ha
    have e : restrictLabel 0 t' u = restrictLabel 0 l' v := by
      have h₀ := hv.pullback l'
      rw [← pullback_comp, ← pullback_comp, ← s'.w] at h₀
      apply hα.ext (hu.pullback t') h₀
      change restrictLabel 0 α (restrictLabel 0 t' u) = restrictLabel 0 α (restrictLabel 0 l' v)
      rw [← restrictLabel_square wt, ← restrictLabel_square wl, eu, ev, restrictLabel_square s.w]
    obtain ⟨z, ez, fz⟩ := h'.vertices.lift u v e
    refine ⟨z, ⟨h'.intertwines ?_ ?_, ?_⟩, fun q hq ↦ h'.vertices.ext ?_ ?_⟩
    · rw [ez]
      exact hu
    · rw [fz]
      exact hv
    · change restrictLabel 0 δ z = a
      apply h.vertices.ext
      · rw [restrictLabel_square wr, ez, eu]
      · rw [restrictLabel_square wb, fz, ev]
    · exact (uu _ ⟨hq.1.pullback r', (restrictLabel_square wr q).symm.trans
        (congrArg (restrictLabel 0 r) hq.2)⟩).trans ez.symm
    · exact (uv _ ⟨hq.1.pullback b', (restrictLabel_square wb q).symm.trans
        (congrArg (restrictLabel 0 b) hq.2)⟩).trans fz.symm

end EtaleHomotopy.EdgeCocycle.Comparison
