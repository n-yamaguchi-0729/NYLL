/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Envelope

/-!
# Relative contraction of a cofree simplicial set

Two maps to the envelope admit a homotopy that is constant on every
subspace where they agree. Use the initial vertex of the interval
simplex to select the value of the underlying graded function.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Envelope

variable {A B X : SSet.{u}} (f g : A ⟶ envelope X)

theorem lift_value (a : ∀ i, A.obj i → X.obj i) (i) (x : A.obj i) :
    (lift a).app i x i (𝟙 i) = a i x := by
  change a i (A.map (𝟙 i) x) = _
  rw [A.map_id]
  rfl

/-- The cylinder determined by a pair of maps into a cofree object. -/
def cylinder : A ⊗ Δ[1] ⟶ envelope X :=
  lift fun i z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 0 then f.app i z.1 i (𝟙 i)
                 else g.app i z.1 i (𝟙 i)

/-- The cylinder restricts to the first map at time zero. -/
theorem cylinder_zero : SSet.ι₀ ≫ cylinder f g = f := by
  apply ext
  intro i x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cylinder, lift_value]
  rfl

/-- The cylinder restricts to the second map at time one. -/
theorem cylinder_one : SSet.ι₁ ≫ cylinder f g = g := by
  apply ext
  intro i x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cylinder, lift_value]
  rfl

/-- The cylinder is stationary on the equalizer. -/
theorem cylinder_rel (a : B ⟶ A) (h : a ≫ f = a ≫ g) :
    a ▷ Δ[1] ≫ cylinder f g = fst B Δ[1] ≫ a ≫ f := by
  apply ext
  intro i x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cylinder, lift_value]
  have h' : f.app i (a.app i x.1) = g.app i (a.app i x.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h i) x.1
  split
  · rfl
  · exact congrArg (fun z : (envelope X).obj i ↦ z i (𝟙 i)) h'.symm

end EtaleHomotopy.Whitehead.Envelope
