/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementCoextension
public import Nyll.EtaleHomotopy.Descent.RefinementLift
public import Nyll.EtaleHomotopy.Descent.RefinementSpecial
public import Nyll.EtaleHomotopy.Site.RestrictionExact

/-!
# Refinement and lifting at a bidegree

Start with a special refinement lifting a prescribed étale cover of one
level of a row, and then pull back its coextension. Applying this to
the section lifting problem works for every bidegree and, in particular,
for the diagonal terms used in Friedlander's Theorem 3.8.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)
  {s : SimplexCategoryᵒᵖ} {n : ℕ}

/-- A cover of a single bidegree can be realized by a special refinement
of the full simplicial hypercover. -/
theorem exists_special_refinement {T : (X.obj s).Etale}
    (p : T ⟶ (U.row s).levelOpen n) [Surjective p.left] :
    ∃ (W : SimplicialHypercover X) (ψ : W ⟶ U) (q : (W.row s).levelOpen n ⟶ T),
      ψ.down.IsSpecial ∧ q ≫ p = (ψ.down.app s).levels.app (op ⦋n⦌) := by
  obtain ⟨V, φ, q, hφ, hq⟩ := (U.row s).exists_special_refinement p
  obtain ⟨W, ψ, r, hψ, hr⟩ := U.exists_row_refinement φ.down hφ
  refine ⟨W, ⟨ψ⟩, r.levels.app (op ⦋n⦌) ≫ q, hψ, ?_⟩
  erw [Category.assoc, hq]
  exact MorphismProperty.Over.Hom.ext (hr n)

/-- Lift an arbitrary section at any bidegree along a sheaf epimorphism. -/
theorem exists_special_section_lift {F G : AbelianSheaf X} (η : F ⟶ G) [Epi η]
    (s : SimplexCategoryᵒᵖ) (n : ℕ)
    (x : G.obj.obj (op ((levelInclusion X s).obj ((U.row s).levelOpen n)))) :
    ∃ (V : SimplicialHypercover X) (φ : V ⟶ U)
      (y : F.obj.obj (op ((levelInclusion X s).obj ((V.row s).levelOpen n)))),
      φ.down.IsSpecial ∧ η.hom.app _ y =
        G.obj.map ((levelInclusion X s).map ((φ.down.app s).levels.app (op ⦋n⦌))).op x := by
  let R := restrictSheaf X s Ab.{u + 1}
  have : Epi (R.map η) := R.map_epi η
  obtain ⟨W, g, hg, t, ht⟩ :=
    exists_etale_section_lift (U := (U.row s).levelOpen n) (R.map η) x
  obtain ⟨V, φ, q, hφ, hq⟩ := U.exists_special_refinement g
  refine ⟨V, φ, (R.obj F).obj.map q.op t, hφ, ?_⟩
  change (R.map η).hom.app _ ((R.obj F).obj.map q.op t) =
    (R.obj G).obj.map ((φ.down.app s).levels.app (op ⦋n⦌)).op x
  erw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp, hq]
  rfl

end EtaleHomotopy.SimplicialHypercover
