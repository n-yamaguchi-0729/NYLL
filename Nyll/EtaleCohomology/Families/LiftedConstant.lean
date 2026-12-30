/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.ConstantComparison
public import Nyll.EtaleCohomology.Classical.AbelianSheafFunctors
public import Nyll.EtaleCohomology.Sites.CoefficientInverseImage

/-!
# The lifted constant sheaf and its inverse image

Keep the universe lift of the original coefficient sheaf, so that
coefficient reduction and the comparison on cohomology are canonical.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Cohomology.CoefficientLift
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

/-- Constant sheaves on the small site, lifted into the object universe. -/
abbrev liftedConstant (X : Scheme.{u}) :
    AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The comparison of the two pullback functors under a change of universe. -/
abbrev liftComparison :=
  Sites.coefficientInverseImageComparison (smallEtaleBaseChange f)
    AddCommGrpCat.uliftFunctor.{u + 1, u}
    (etaleAbelianPullbackPushforwardAdjunction f) (smallEtaleAdjunctionAb f)

/-- The coefficient morphism on a lifted constant abelian sheaf. -/
def liftedConstantPullback :
    liftedConstant Y ⋙ smallEtalePullbackAb f ⟶ liftedConstant X :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      (liftComparison f) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (etaleAbelianPullbackConstantIso f).hom
      (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u})

local instance liftSheafification (T : Scheme.{u}) :
    T.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  (etaleUlift_properties.{u, u, u + 1} T).1

/-- The coefficient map is invertible, including for a closed immersion. -/
instance (A : AddCommGrpCat.{u}) : IsIso ((liftedConstantPullback f).app A) := by
  have : IsIso ((liftComparison f).app ((constantSheaf Y.smallEtaleTopology _).obj A)) :=
    Sites.isIso_coefficientInverseImageComparison_constant (smallEtaleBaseChange f)
      AddCommGrpCat.uliftFunctor.{u + 1, u} (etaleAbelianPullbackPushforwardAdjunction f)
      (smallEtaleAdjunctionAb f) terminalIsTerminal
      (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ Y.Etale)) A
  simp only [liftedConstantPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
    Functor.whiskerRight_app]
  infer_instance

/-- The two routes from the lifted inverse image to the constant sheaf
on the lifted coefficient group agree. -/
theorem liftedConstantPullback_hom (A : AddCommGrpCat.{u}) :
    (liftedConstantPullback f).app A ≫
      (constantCommuteCompose X.smallEtaleTopology
        AddCommGrpCat.uliftFunctor.{u + 1, u}).hom.app A =
    (smallEtalePullbackAb f).map
      ((constantCommuteCompose Y.smallEtaleTopology
        AddCommGrpCat.uliftFunctor.{u + 1, u}).hom.app A) ≫
      (smallEtalePullbackAbConstantIso f).hom.app
        (AddCommGrpCat.uliftFunctor.{u + 1, u}.obj A) := by
  simp only [liftedConstantPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
    Functor.whiskerRight_app, Category.assoc]
  rw [← constantComparison]
  exact Sites.coefficientInverseImageComparison_constant (smallEtaleBaseChange f)
    AddCommGrpCat.uliftFunctor.{u + 1, u} (etaleAbelianPullbackPushforwardAdjunction f)
    (smallEtaleAdjunctionAb f) terminalIsTerminal
    (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ Y.Etale)) A

end EtaleCohomology.Families
