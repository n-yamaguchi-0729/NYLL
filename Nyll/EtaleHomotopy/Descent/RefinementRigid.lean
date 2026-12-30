/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.RowComparison
public import Nyll.EtaleHomotopy.Descent.RefinementSpecial
public import Nyll.EtaleHomotopy.Hypercover.RowAdjunction

/-!
# Rigid refinements over one row

A special map into the underlying hypercover of a rigid row admits
a rigid refinement over that row. Take a common refinement with the
coextension of this new row. Thinness of the rigid index makes the
factorization commute strictly, before passing to homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.HRR

variable {P : PointFamily.{u}} (X : P.Base) (U : HRR P X.obj)
  {s : SimplexCategoryᵒᵖ} {n : ℕ}

/-- A special refinement of a row factors the actual restriction of
some rigid refinement of the entire simplicial hypercover. -/
theorem exists_row_factorization {V : Hypercover (X.obj.obj s)}
    (φ : V ⟶ (ordinary X U).row s) (hφ : φ.down.IsSpecial) :
    ∃ (W : HRR P X.obj) (i : W ⟶ U) (q : (ordinary X W).row s ⟶ V),
      q ≫ φ = (SimplicialHypercover.evaluate X.obj s).map ((forget X).map i) := by
  have := LocallyNoetherianLevels.level (X := X.obj) s
  let E := evaluate P X.obj s
  let R := RigidIndex.forget (PointFamily.covers_levels X s)
  obtain ⟨V', f, ψ, hf⟩ := hφ.exists_rigid_refinement (R := E.obj U)
  let g : R.obj V' ⟶ V := ⟨ψ⟩
  have hg : R.map f = g ≫ φ := ULift.ext hf
  let T := (coextend P X.obj s).obj V'
  let W := IsCofiltered.min U T
  let i : W ⟶ U := IsCofiltered.minToLeft U T
  let j : W ⟶ T := IsCofiltered.minToRight U T
  let l : E.obj W ⟶ V' := E.map j ≫ (evaluationAdjunction P X.obj s).counit.app V'
  have h : l ≫ f = E.map i := Subsingleton.elim _ _
  refine ⟨W, i, R.map l ≫ g, ?_⟩
  erw [Category.assoc, ← hg, ← R.map_comp, h]
  rfl

/-- Prescribe a cover of any bidegree while keeping the refinement rigid. -/
theorem exists_rigid_level_refinement {T : (X.obj.obj s).Etale}
    (p : T ⟶ ((ordinary X U).row s).levelOpen n) [Surjective p.left] :
    ∃ (W : HRR P X.obj) (i : W ⟶ U)
      (q : ((ordinary X W).row s).levelOpen n ⟶ T),
      q ≫ p = (((forget X).map i).down.app s).levels.app (op ⦋n⦌) := by
  obtain ⟨V, φ, q, hφ, hq⟩ := ((ordinary X U).row s).exists_special_refinement p
  obtain ⟨W, i, r, hr⟩ := exists_row_factorization X U φ hφ
  refine ⟨W, i, r.down.levels.app (op ⦋n⦌) ≫ q, ?_⟩
  erw [Category.assoc, hq]
  have h := congrArg (fun f : (ordinary X W).row s ⟶ (ordinary X U).row s ↦
    f.down.app n trivial) hr
  exact MorphismProperty.Over.Hom.ext h

end EtaleHomotopy.HRR
