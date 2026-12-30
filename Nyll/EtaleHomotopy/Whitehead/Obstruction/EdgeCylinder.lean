/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderFaces
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Gauge

/-!
# Changes of frame on a relative cylinder

A change of frame which is the identity over the subspace prescribes an
edge cocycle on the cylinder. Both ends are specified and the cocycle
on the wall is constant along the interval.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

open RelativeCylinder

variable {G : Type v} [Group G] {A B : SSet.{u}} (i : A ⟶ B)

theorem side_ext {c d : EdgeCocycle G (side i).toSSet}
    (hw : c.pullback (wall i) = d.pullback (wall i))
    (h₀ : c.pullback (side₀ i) = d.pullback (side₀ i))
    (h₁ : c.pullback (side₁ i) = d.pullback (side₁ i)) : c = d := by
  refine EdgeCocycle.ext (funext fun e ↦ ?_)
  rcases side_cases i e with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact congrArg (fun t ↦ t.c z) hw
  · exact congrArg (fun t ↦ t.c z) h₀
  · exact congrArg (fun t ↦ t.c z) h₁

theorem exists_cylinder (c d : EdgeCocycle G B) (a : B _⦋0⦌ → G)
    (ha : c.Intertwines d a) (hi : a ∘ i.app _ = 1) :
    ∃ z : EdgeCocycle G (B ⊗ Δ[1]), z.pullback SSet.ι₀ = c ∧ z.pullback SSet.ι₁ = d ∧
      z.pullback (i ▷ Δ[1]) = (c.pullback i).pullback (fst A Δ[1]) := by
  let p : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → G :=
    fun x ↦ if SSet.stdSimplex.asOrderHom x.2 0 = 1 then a x.1 else 1
  have e₀ : p ∘ SSet.ι₀.app _ = (1 : B _⦋0⦌ → G) := by
    funext x
    dsimp only [Function.comp_apply, p]
    erw [SSet.ι₀_app_snd_apply x 0, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have e₁ : p ∘ SSet.ι₁.app _ = a := by
    funext x
    dsimp only [Function.comp_apply, p]
    erw [SSet.ι₁_app_snd_apply x 0, ite_eq_left rfl]
    rfl
  have ew : p ∘ (i ▷ Δ[1]).app _ = 1 := by
    funext x
    change (if SSet.stdSimplex.asOrderHom x.2 0 = 1 then a (i.app _ x.1) else 1) = 1
    rw [show a (i.app _ x.1) = 1 from congrFun hi x.1, ite_self]
  refine ⟨(c.pullback (fst B Δ[1])).change p, ?_, ?_, ?_⟩
  · rw [change_pullback, e₀, ← pullback_comp, SSet.ι₀_fst, pullback_id]
    exact (Intertwines.refl _).eq_change.symm
  · rw [change_pullback, e₁, ← pullback_comp, SSet.ι₁_fst, pullback_id]
    exact ha.eq_change.symm
  · rw [change_pullback, ew, ← pullback_comp, whiskerRight_fst, pullback_comp]
    exact (Intertwines.refl _).eq_change.symm

end EtaleHomotopy.EdgeCocycle
