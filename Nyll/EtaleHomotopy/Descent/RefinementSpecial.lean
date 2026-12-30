/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementBoundary
public import Nyll.EtaleHomotopy.Descent.RefinementLevels

/-!
# A special refinement lifting a prescribed level

An étale surjection to any one level of a hypercover can be realized
by a special refinement. The coordinate description works also in
degree zero and makes no assumption about degeneracy maps being closed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X T : Scheme.{u}} {n : ℕ}

namespace LevelRefinement

variable (U : EtaleDiagram X allDegrees) (p : T ⟶ U.obj n trivial) [Etale p] [Surjective p]

/-- The projection from the refined diagram is a special map. -/
theorem isSpecial : (projection U p).IsSpecial := by
  apply EtaleDiagram.Hom.isSpecial_of_lift
  intro P i m hm b y e
  choose t ht hc using exists_coordinate U p b y e
  let x : P.spec i ⟶ (diagram U p).obj m hm := Power.lift (operators U m) p y t ht
  have hx : x ≫ forget U p m = y := Power.lift_π _ _ _ _ _
  have hxt (a : ⦋n⦌ ⟶ ⦋m⦌) : x ≫ proj U p a = t a :=
    Power.lift_proj (operators U m) p y t ht a
  refine ⟨x, EtaleDiagram.matching_ext ?_ ?_, hx⟩
  · have he := congrArg (· ≫ (U.prior m trivial).matchingπ) e
    rw [Category.assoc, EtaleDiagram.Hom.matchingMap_π, Category.comp_id,
      Category.assoc, EtaleDiagram.comparison_π] at he
    rw [Category.assoc, EtaleDiagram.comparison_π]
    exact (Category.assoc x (forget U p m) (U.π m trivial)).symm.trans
      ((congrArg (· ≫ U.π m trivial) hx).trans he.symm)
  intro k d hk
  rw [Category.assoc, EtaleDiagram.comparison_face]
  apply hom_ext U p
  · exact (Category.assoc x (operator U p d) (forget U p k)).trans
      ((congrArg (x ≫ ·) (operator_forget U p d)).trans
        ((Category.assoc x _ _).symm.trans ((congrArg (· ≫ U.map d trivial trivial) hx).trans
          (face_forget U p b y e d hk).symm)))
  intro c
  exact (Category.assoc x (operator U p d) (proj U p c)).trans
    ((congrArg (x ≫ ·) (operator_proj U p d c)).trans
      ((hxt (c ≫ d)).trans (hc (c ≫ d) k hk c d rfl)))

end LevelRefinement

/-- On underlying schemes one can prescribe a cover of one term. -/
theorem Hypercover.exists_special_refinement_left (U : Hypercover X)
    (p : T ⟶ U.obj n trivial) [Etale p] [Surjective p] :
    ∃ (W : Hypercover X) (φ : W ⟶ U) (q : W.obj n trivial ⟶ T),
      φ.down.IsSpecial ∧ q ≫ p = φ.down.app n trivial := by
  let ψ := LevelRefinement.projection U.toEtaleDiagram (n := n) p
  have hψ : ψ.IsSpecial := LevelRefinement.isSpecial U.toEtaleDiagram p
  exact ⟨Hypercover.ofSpecial hψ, ⟨ψ⟩, LevelRefinement.proj U.toEtaleDiagram p (𝟙 ⦋n⦌), hψ,
    LevelRefinement.proj_id_p U.toEtaleDiagram p⟩

/-- A special refinement factoring through an étale cover in any given degree. -/
theorem Hypercover.exists_special_refinement (U : Hypercover X)
    {V : X.Etale} (p : V ⟶ U.levelOpen n) [Surjective p.left] :
    ∃ (W : Hypercover X) (φ : W ⟶ U) (q : W.levelOpen n ⟶ V),
      φ.down.IsSpecial ∧ q ≫ p = φ.down.levels.app (op ⦋n⦌) := by
  obtain ⟨W, φ, q, hφ, hq⟩ := U.exists_special_refinement_left (n := n) p.left
  have h : q ≫ V.hom = W.π n trivial := by
    have w : p.left ≫ U.π n trivial = V.hom := MorphismProperty.Over.w p
    rw [← w, ← Category.assoc, hq, EtaleDiagram.Hom.w, Category.comp_id]
  exact ⟨W, φ, MorphismProperty.Over.homMk q h, hφ, MorphismProperty.Over.Hom.ext hq⟩

end EtaleHomotopy
