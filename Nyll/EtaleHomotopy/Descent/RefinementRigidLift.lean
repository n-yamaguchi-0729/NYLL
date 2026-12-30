/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementRigid
public import Nyll.EtaleHomotopy.Descent.RefinementLift
public import Nyll.EtaleHomotopy.Site.RestrictionExact

/-!
# Lifting diagonal sections by rigid refinements

The obstruction to lifting a section along a sheaf epimorphism is
removed by an étale cover of its domain. The rigid refinement theorem
realizes that cover in the prescribed bidegree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.HRR

variable {P : PointFamily.{u}} (X : P.Base) (U : HRR P X.obj)

/-- Lift an arbitrary section at any bidegree after a rigid refinement. -/
theorem exists_rigid_section_lift {F G : AbelianSheaf X.obj} (η : F ⟶ G) [Epi η]
    (s : SimplexCategoryᵒᵖ) (n : ℕ)
    (x : G.obj.obj (op ((levelInclusion X.obj s).obj (((ordinary X U).row s).levelOpen n)))) :
    ∃ (V : HRR P X.obj) (i : V ⟶ U)
      (y : F.obj.obj (op ((levelInclusion X.obj s).obj (((ordinary X V).row s).levelOpen n)))),
      η.hom.app _ y = G.obj.map ((levelInclusion X.obj s).map
        ((((forget X).map i).down.app s).levels.app (op ⦋n⦌))).op x := by
  let R := restrictSheaf X.obj s Ab.{u + 1}
  have : Epi (R.map η) := R.map_epi η
  obtain ⟨W, g, hg, t, ht⟩ :=
    exists_etale_section_lift (U := ((ordinary X U).row s).levelOpen n) (R.map η) x
  obtain ⟨V, i, q, hq⟩ := exists_rigid_level_refinement X U g
  refine ⟨V, i, (R.obj F).obj.map q.op t, ?_⟩
  change (R.map η).hom.app _ ((R.obj F).obj.map q.op t) =
    (R.obj G).obj.map ((((forget X).map i).down.app s).levels.app (op ⦋n⦌)).op x
  erw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp, hq]
  rfl

end EtaleHomotopy.HRR
