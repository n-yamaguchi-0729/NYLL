/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LiftedConstant

/-!
# Coherence of lifted constant coefficients

The pullback comparison for the original coefficient convention is
compatible with composition, including a named composite. This is
needed when the composite with a Galois automorphism is the same map.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Cohomology.CoefficientLift
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] liftSheafification

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (w : fg = f ≫ g)

private theorem constantPullback_comp (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAbComp' f g fg w).hom.app
        ((constantSheaf Z.smallEtaleTopology Ab.{u + 1}).obj A) ≫
      (smallEtalePullbackAbConstantIso fg).hom.app A =
    (smallEtalePullbackAb f).map ((smallEtalePullbackAbConstantIso g).hom.app A) ≫
      (smallEtalePullbackAbConstantIso f).hom.app A := by
  have h := congrArg (fun e => e.hom.app A) (smallEtalePullbackAbConstantIso_comp f g fg w)
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp] using h

/-- Inverse images along a composite respect the lifted comparison. -/
theorem liftedConstantPullback_comp (A : AddCommGrpCat.{u}) :
    (smallEtalePullbackAbComp' f g fg w).hom.app ((liftedConstant Z).obj A) ≫
      (liftedConstantPullback fg).app A =
    (smallEtalePullbackAb f).map ((liftedConstantPullback g).app A) ≫
      (liftedConstantPullback f).app A := by
  let V := AddCommGrpCat.uliftFunctor.{u + 1, u}
  have hn := (smallEtalePullbackAbComp' f g fg w).hom.naturality
    ((constantCommuteCompose Z.smallEtaleTopology V).hom.app A)
  simp only [Functor.comp_map] at hn
  rw [← cancel_mono ((constantCommuteCompose X.smallEtaleTopology V).hom.app A),
    Category.assoc, Category.assoc, liftedConstantPullback_hom, liftedConstantPullback_hom,
    ← Category.assoc, ← hn, Category.assoc]
  let t := (constantCommuteCompose Z.smallEtaleTopology V).hom.app A
  refine (congrArg ((smallEtalePullbackAb f).map ((smallEtalePullbackAb g).map t) ≫ ·)
    (constantPullback_comp f g fg w (V.obj A))).trans ?_
  rw [← Category.assoc ((smallEtalePullbackAb f).map ((liftedConstantPullback g).app A)),
    ← Functor.map_comp, liftedConstantPullback_hom, Functor.map_comp, Category.assoc]

end EtaleCohomology.Families
