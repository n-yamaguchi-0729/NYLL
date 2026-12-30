/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Family

/-!
# Combinatorial homotopies from interval-indexed maps

The prism operators of an interval-indexed family make sense in any
category. Applying all corepresentables reduces their identities to
the simplicial set case. This lets us use the same homotopy on chains
of representables and on cochains of an arbitrary presheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe v s

namespace EtaleHomotopy

variable {C : Type s} [Category.{v} C] {X Y : SimplicialObject C}
  {f g : X ⟶ Y} (h : ∀ n : ℕ, (⦋n⦌ ⟶ ⦋1⦌) → (X _⦋n⦌ ⟶ Y _⦋n⦌))
  (hn : ∀ {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋1⦌),
    X.map b.op ≫ h m (b ≫ a) = h n a ≫ Y.map b.op)
  (hz : ∀ n, h n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) = f.app (op ⦋n⦌))
  (ho : ∀ n, h n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = g.app (op ⦋n⦌))

/-- Insert the repeated vertex of a prism and then apply the homotopy
evaluated at the interval simplex that changes value there. -/
def combinatorialHomotopyOfFamily : SimplicialObject.Homotopy f g := by
  have hom_ext_of_coyoneda {A B : C} {a b : A ⟶ B}
      (w : ∀ T : Cᵒᵖ, (coyoneda.obj T).map a = (coyoneda.obj T).map b) : a = b :=
    yoneda.map_injective (NatTrans.ext (funext w))
  let H (T : Cᵒᵖ) :=
    (simplicialHomotopyOfFamily (coyoneda.obj T) h hn hz ho).toSimplicialObjectHomotopy
  refine ⟨fun {n} i ↦ X.σ i ≫ h (n + 1) (SSet.stdSimplex.objEquiv
    (SSet.stdSimplex.objMk₁.{v} i.succ.castSucc)),
    fun n ↦ ?_, fun n ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_, fun i j hji ↦ ?_,
    fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  all_goals
    apply hom_ext_of_coyoneda
    intro T
    simp only [Functor.map_comp]
  · exact (H T).h_zero_comp_δ_zero n
  · exact (H T).h_last_comp_δ_last n
  · exact (H T).h_succ_comp_δ_castSucc_of_lt i j hij
  · exact (H T).h_succ_comp_δ_castSucc_succ j
  · exact (H T).h_castSucc_comp_δ_succ_of_lt i j hji
  · exact (H T).h_comp_σ_castSucc_of_le i j hij
  · exact (H T).h_comp_σ_succ_of_lt i j hji

end EtaleHomotopy
