/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreEquivalence
public import Nyll.EtaleCohomology.Families.FibreRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.FrobeniusComparison

/-!
# Naturality of evaluation at a geometric point

The comparison sends the restriction of a class on the total space
to the pullback of its edge section. It is natural even for coefficient
maps that change rings, and is defined on the original cohomology.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme Stacks.EtaleCohomology EtaleFundamentalGroups.Cohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- Transport naturality across a comparison without unfolding the two
-- functors or choosing an inverse natural transformation.
private theorem section_naturality {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) {A B : C} (a : A ⟶ B) [IsIso (α.app B)]
    {S : D} {x : S ⟶ F.obj A} {y : S ⟶ F.obj B}
    {u : S ⟶ G.obj A} {v : S ⟶ G.obj B}
    (hx : x ≫ α.app A = u) (hy : y ≫ α.app B = v) (h : v = u ≫ G.map a) :
    y = x ≫ F.map a := by
  apply (cancel_mono (α.app B)).mp
  rw [hy, h, Category.assoc, α.naturality a, ← Category.assoc, hx]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X Y T : Scheme.{u}}
    (b : Spec (.of Ω) ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g) (i : ℕ) (A : AddCommGrpCat.{u})

variable [IsIso ((constantBaseChange b g h e w i).app A)]

/-- Coefficient naturality of evaluation on a geometric fibre. -/
theorem fibreEquiv_naturality (B : AddCommGrpCat.{u})
    [IsIso ((constantBaseChange b g h e w i).app B)] (a : A ⟶ B)
    (x : Sheaf.H.{u} ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj A) i) :
    fibreEquiv b g h e w i B
        (Sheaf.H.map ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).map a) i x) =
      fibreEquiv b g h e w i A x ≫ (smallEtalePullbackAb b).map
        (((smallEtalePushforwardAb g).rightDerived i).map ((liftedConstant X).map a)) := by
  refine section_naturality (constantBaseChange b g h e w i) a
    (fibreEquiv_comp b g h e w i A x)
    (fibreEquiv_comp b g h e w i B
      (Sheaf.H.map ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).map a) i x)) ?_
  have hl := Stacks.ArtinSchreier.smallEtaleSheafHUliftAddEquiv_map T
    ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).map a) i x
  have hm := Sheaf.H.map_apply ((liftedConstant T).map a) (smallEtaleSheafHUliftAddEquiv T _ i x)
  exact (congrArg (edgeMap h i ((liftedConstant T).obj B)) (hl.trans hm)).trans
    (edgeMap_naturality h i ((liftedConstant T).map a) (smallEtaleSheafHUliftAddEquiv T _ i x))

/-- The edge section of a global class evaluated at a geometric point
is its original restriction to the geometric fibre. -/
theorem fibreEquiv_pullback
    (x : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) i) :
    fibreEquiv b g h e w i A (constantCohomologyPullback e A i x) =
      pullSection b (edgeMap g i ((liftedConstant X).obj A)
        (smallEtaleSheafHUliftAddEquiv X _ i x)) := by
  apply (cancel_mono ((constantBaseChange b g h e w i).app A)).mp
  refine (fibreEquiv_comp b g h e w i A (constantCohomologyPullback e A i x)).trans ?_
  exact (congrArg (edgeMap h i ((liftedConstant T).obj A))
    (lift_constantCohomologyPullback e A i x)).trans
      (edgeMap_pullback b g h e w ((liftedConstantPullback e).app A) i
        (smallEtaleSheafHUliftAddEquiv X _ i x))

end EtaleCohomology.Families
