/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelWildKernel
public import Nyll.ProCGroups.GroupTheory.SplitSemidirect

/-! # The wild-by-tame decomposition of the finite-extension presentation -/

public section

namespace JannsenWingberg.FiniteExtensionModel

variable (p : ℕ) [Fact p.Prime] (f n s : ℕ) (g : ℤ_[p]ˣ)
  (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

/-- The presented group is the semidirect product of its wild subgroup with the
marked tame group. In these coordinates, the equivalence multiplies the wild
element by the lift along the specified tame section. -/
theorem exists_wildTame_semidirectProduct_equiv (hf : 0 < f) :
    let W := wildSubgroup p f n s g β a b
    let T := TamePresentation.Carrier (p ^ f)
    ∃ (φ : T →* MulAut W) (e : W ⋊[φ] T ≃* Carrier p f n s g β a b),
      ∀ (w : W) (t : T), e ⟨w, t⟩ = w.val * tameSection p f n s g β a b t := by
  dsimp only
  rw [wildSubgroup_eq_ker p f n s g β a b hf]
  let π := (tameProjection p f n s g β a b hf).toMonoidHom
  let σ := (tameSection p f n s g β a b).toMonoidHom
  have hσ : π.comp σ = MonoidHom.id _ :=
    congrArg ContinuousMonoidHom.toMonoidHom (tameProjection_comp_tameSection p f n s g β a b hf)
  exact ⟨_, ProCGroups.splitKernelSemidirectMulEquiv π σ hσ,
    ProCGroups.splitKernelSemidirectMulEquiv_apply π σ hσ⟩

end JannsenWingberg.FiniteExtensionModel
