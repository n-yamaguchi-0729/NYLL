/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LiftedConstant

/-!
# The source of cohomology under universe lifting

The integer sheaf representing sections is a constant sheaf. Keeping
track of the two lifts of the integer group makes the inverse image
square commute on the nose.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Cohomology.CoefficientLift
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] liftSheafification

private noncomputable def integerMap :
    AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶
      AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨⟨x.down⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private theorem lift_integerMap (X : Scheme.{u}) :
    (constantSheafUliftIso.{u, u + 1} X.smallEtaleTopology).hom ≫
      (constantCommuteCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).hom.app
        (AddCommGrpCat.of (ULift.{u} ℤ)) =
      (constantSheaf X.smallEtaleTopology Ab.{u + 1}).map integerMap := by
  let J := X.smallEtaleTopology
  let V := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let e := sheafComposeNatIso J V (sheafificationAdjunction J Ab.{u})
    (sheafificationAdjunction J Ab.{u + 1})
  let A := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  change ((constantSheaf J Ab.{u + 1}).map integerMap ≫ e.hom.app A) ≫
    e.inv.app A ≫ (presheafToSheaf J Ab.{u + 1}).map (𝟙 _) = _
  erw [Category.assoc, Iso.hom_inv_id_app_assoc, CategoryTheory.Functor.map_id, Category.comp_id]

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The unit square after inverse image along an arbitrary scheme map. -/
theorem liftedUnit_pullback :
    (constantSheafUliftIso.{u, u + 1} X.smallEtaleTopology).hom ≫
      (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
        ((etaleAbelianPullbackConstantIso f).inv.app (AddCommGrpCat.of (ULift.{u} ℤ))) =
    (smallEtalePullbackAbConstantIso f).inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
      (smallEtalePullbackAb f).map (constantSheafUliftIso.{u, u + 1} Y.smallEtaleTopology).hom ≫
      (liftComparison f).app ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  let A := AddCommGrpCat.of (ULift.{u} ℤ)
  let V := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let Q := sheafCompose X.smallEtaleTopology V
  have hc := liftedConstantPullback_hom f A
  simp only [liftedConstantPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
    Functor.whiskerRight_app, Category.assoc] at hc
  rw [← cancel_mono (Q.map ((etaleAbelianPullbackConstantIso f).hom.app A)),
    ← cancel_mono ((constantCommuteCompose X.smallEtaleTopology V).hom.app A)]
  simp only [Category.assoc]
  rw [← Q.map_comp_assoc, Iso.inv_hom_id_app, Q.map_id, Category.id_comp, hc,
    ← Functor.map_comp_assoc, lift_integerMap, lift_integerMap]
  have h := (smallEtalePullbackAbConstantIso f).inv.naturality integerMap
  simp only [Functor.comp_map] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end EtaleCohomology.Families
