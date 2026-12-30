/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.BoundedStalk
public import Nyll.EtaleCohomology.Families.LocalSystemRestriction

/-!
# Finite monodromy on the original stalk

The action of an automorphism of a geometric point on a stalk on the
original small étale site is its fundamental group action on the
associated monodromy module.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

/-- Two descriptions of a stalk that commute with a given map
also commute with it when compared directly. -/
theorem compare_via_stalk {C : Type*} [Category* C] {A A' M M' N N' : C}
    (u : A ≅ M) (v : A ≅ N) (u' : A' ≅ M') (v' : A' ≅ N')
    {a : A ⟶ A'} {m : M ⟶ M'} {n : N ⟶ N'}
    (h₁ : a ≫ u'.hom = u.hom ≫ m) (h₂ : a ≫ v'.hom = v.hom ≫ n) :
    m ≫ (u'.symm ≪≫ v').hom = (u.symm ≪≫ v).hom ≫ n := by
  apply (cancel_epi u.hom).mp
  rw [← Category.assoc, ← h₁, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc, ← Category.assoc u.hom, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact h₂

variable (B : BigEtaleSite.{u}) {Y : B.Scheme} [ConnectedSpace Y.obj]
    {x z : GeometricPoint Y.obj} (t : finiteEtaleFiberFunctor z ≅ finiteEtaleFiberFunctor x)
    {F G : Sheaf Y.obj.smallEtaleTopology Ab.{u + 1}} (hF : IsFiniteSystem B Y F)

/-- The abelian group at a geometric point, read on the original small étale site. -/
def stalkModuleIso :
    ((Scheme.pointSmallEtale z.hom).sheafFiber (A := Ab.{u + 1})).obj F ≅
      (sectionModule B Y x hF).obj.obj.obj.V :=
  ((boundedStalkIso B Y z).app F).symm ≪≫
    (finiteLocallyConstantAbelianStalkIso B Y t).app (boundedSystem B hF)

/-- Naturality of the comparison, including changes of coefficient level. -/
theorem stalkModuleIso_naturality (hG : IsFiniteSystem B Y G) (a : F ⟶ G) :
    ((Scheme.pointSmallEtale z.hom).sheafFiber (A := Ab.{u + 1})).map a ≫
        (stalkModuleIso B t hG).hom =
      (stalkModuleIso B t hF).hom ≫ (sectionModuleMap B hF hG a x).hom.hom.hom.hom := by
  let m : boundedSystem B hF ⟶ boundedSystem B hG := ObjectProperty.homMk
    ((toBoundedSite B Y Ab.{u + 1}).map a)
  exact compare_via_stalk ((boundedStalkIso B Y z).app F)
    ((finiteLocallyConstantAbelianStalkIso B Y t).app (boundedSystem B hF))
    ((boundedStalkIso B Y z).app G)
    ((finiteLocallyConstantAbelianStalkIso B Y t).app (boundedSystem B hG))
    ((boundedStalkIso B Y z).hom.naturality a)
    ((finiteLocallyConstantAbelianStalkIso B Y t).hom.naturality m)

/-- The pulled-back action is conjugate to the actual action on the stalk. -/
theorem stalkModuleIso_action (a : GeometricPoint.Hom z z) (σ : EtaleFundamentalGroup Y.obj z)
    (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    (GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom Y.obj a)).app F ≫
        (stalkModuleIso B t hF).hom =
      (stalkModuleIso B t hF).hom ≫
        ((sectionModule B Y x hF).obj.obj.obj.ρ (etaleFundamentalGroupMulEquiv t σ)).asHom := by
  let u := (boundedStalkIso B Y z).app F
  let v := (finiteLocallyConstantAbelianStalkIso B Y t).app (boundedSystem B hF)
  exact compare_via_stalk u v u v (boundedStalkIso_action B Y z F a)
    (geometricPointStalkMap_finiteLocallyConstantAbelianStalkIso B Y t a σ hσ
      (boundedSystem B hF))

end EtaleCohomology.Families
