/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Special
public import Nyll.EtaleHomotopy.Finiteness.Cofiltered
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialDelta

/-!
# Lifting cochains on noetherian hypercovers

Every local lifting problem for an epimorphism of étale sheaves on
the simplicial site can be solved after a noetherian special refinement
of the given noetherian hypercover. In particular this applies to
diagonal cochains before passage to homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} (hb : NoetherianLevels X)

include hb

/-- Lift a section in the chosen bidegree after a special refinement
that remains noetherian. -/
theorem SimplicialHypercover.Noetherian.exists_section_lift {U : SimplicialHypercover X}
    (hu : U.Noetherian) {F G : AbelianSheaf X} (η : F ⟶ G) [Epi η]
    (s : SimplexCategoryᵒᵖ) (n : ℕ)
    (x : G.obj.obj (op ((levelInclusion X s).obj ((U.row s).levelOpen n)))) :
    ∃ (V : SimplicialHypercover X) (φ : V ⟶ U)
      (y : F.obj.obj (op ((levelInclusion X s).obj ((V.row s).levelOpen n)))),
      V.Noetherian ∧ φ.down.IsSpecial ∧ η.hom.app _ y =
        G.obj.map ((levelInclusion X s).map ((φ.down.app s).levels.app (op ⦋n⦌))).op x := by
  let R := restrictSheaf X s Ab.{u + 1}
  have : Epi (R.map η) := R.map_epi η
  obtain ⟨W, g, hg, t, ht⟩ :=
    exists_etale_section_lift (U := (U.row s).levelOpen n) (R.map η) x
  obtain ⟨V, φ, q, hv, hφ, hq⟩ := hu.exists_special_refinement hb g
  refine ⟨V, φ, (R.obj F).obj.map q.op t, hv, hφ, ?_⟩
  change (R.map η).hom.app _ ((R.obj F).obj.map q.op t) =
    (R.obj G).obj.map ((φ.down.app s).levels.app (op ⦋n⦌)).op x
  erw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp, hq]
  rfl

/-- The lifting criterion for descent applies within the noetherian
indexing diagram. -/
theorem SimplicialNHR.hasLifts_of_epi {F G : AbelianSheaf X} (η : F ⟶ G) [Epi η] :
    (SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).HasLiftsAlong
      (noetherianHypercover X).ι η.hom := by
  intro n U x
  obtain ⟨V, φ, y, hv, _, hy⟩ := SimplicialHypercover.Noetherian.exists_section_lift
    hb (U := U.obj.as) U.property η (op ⦋n⦌) n x
  exact ⟨⟨SimplicialHR.obj V, hv⟩, ObjectProperty.homMk ((SimplicialHR.quotient X).map φ),
    φ, y, rfl, hy⟩

end EtaleHomotopy
