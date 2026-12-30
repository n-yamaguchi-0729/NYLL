/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.SectionPath

/-!
# Base change of finite monodromy modules

Given an identification of the inverse image with a second local
system, restrict the first monodromy representation and identify it
with the second. This comparison also respects all commutative squares
of morphisms of the two systems.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) {Y Z : B.Scheme} [ConnectedSpace Y.obj] [ConnectedSpace Z.obj]
    (f : Z ⟶ Y) (z : GeometricPoint Z.obj)
    {F G : Sheaf Y.obj.smallEtaleTopology Ab.{u + 1}}
    {F' G' : Sheaf Z.obj.smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B Y F) (hF' : IsFiniteSystem B Z F')
    (u : (smallEtalePullbackAb f.hom).obj F ≅ F')

/-- The equivariant isomorphism at the image point. -/
def sectionBaseChangeIso :
    (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom z)).obj
      (sectionModule B Y (z.map f.hom) hF) ≅ sectionModule B Z z hF' :=
  sectionModulePullbackIso B f z hF ≪≫
    (geometricFibreAbelianEquivalence B Z z).functor.mapIso
      (ObjectProperty.isoMk _ ((toBoundedSite B Z Ab.{u + 1}).mapIso u))

/-- The additive equivalence on the underlying groups. -/
def sectionBaseChange :
    (sectionModule B Y (z.map f.hom) hF).obj.obj.obj.V ≃+
      (sectionModule B Z z hF').obj.obj.obj.V :=
  ((forgetMonodromy _).mapIso
    (sectionBaseChangeIso B f z hF hF' u)).addCommGroupIsoToAddEquiv

/-- The action on the source is restriction along the map on fundamental groups. -/
theorem sectionBaseChange_action (g : EtaleFundamentalGroup Z.obj z)
    (w : (sectionModule B Y (z.map f.hom) hF).obj.obj.obj.V) :
    sectionBaseChange B f z hF hF' u (((sectionModule B Y (z.map f.hom) hF).obj.obj.obj.ρ
        (etaleFundamentalGroupMap f.hom z g)).asHom w) =
      ((sectionModule B Z z hF').obj.obj.obj.ρ g).asHom (sectionBaseChange B f z hF hF' u w) :=
  ConcreteCategory.congr_hom
    ((sectionBaseChangeIso B f z hF hF' u).hom.hom.hom.hom.comm g) w

variable (hG : IsFiniteSystem B Y G) (hG' : IsFiniteSystem B Z G')
    (v : (smallEtalePullbackAb f.hom).obj G ≅ G') (a : F ⟶ G) (b : F' ⟶ G')
    (hab : (smallEtalePullbackAb f.hom).map a ≫ v.hom = u.hom ≫ b)

include hab in
private theorem baseChange_square :
    (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom z)).map
        (sectionModuleMap B hF hG a (z.map f.hom)) ≫
      (sectionBaseChangeIso B f z hG hG' v).hom =
    (sectionBaseChangeIso B f z hF hF' u).hom ≫ sectionModuleMap B hF' hG' b z := by
  let L := (geometricFibreAbelianEquivalence B Z z).functor
  let R := toBoundedSite B Z Ab.{u + 1}
  let m : boundedSystem B (isFiniteSystem_pullback B f hF) ⟶
      boundedSystem B (isFiniteSystem_pullback B f hG) :=
    ObjectProperty.homMk (R.map ((smallEtalePullbackAb f.hom).map a))
  let n : boundedSystem B hF' ⟶ boundedSystem B hG' := ObjectProperty.homMk (R.map b)
  let c : boundedSystem B (isFiniteSystem_pullback B f hF) ⟶ boundedSystem B hF' :=
    ObjectProperty.homMk (R.map u.hom)
  let d : boundedSystem B (isFiniteSystem_pullback B f hG) ⟶ boundedSystem B hG' :=
    ObjectProperty.homMk (R.map v.hom)
  have h : m ≫ d = c ≫ n := by
    apply ObjectProperty.hom_ext
    exact (R.map_comp _ _).symm.trans ((congrArg R.map hab).trans (R.map_comp _ _))
  change _ ≫ (sectionModulePullbackIso B f z hG).hom ≫ L.map d =
    ((sectionModulePullbackIso B f z hF).hom ≫ L.map c) ≫ L.map n
  rw [← Category.assoc, sectionModulePullbackIso_naturality, Category.assoc, Category.assoc]
  exact congrArg ((sectionModulePullbackIso B f z hF).hom ≫ ·)
    ((L.map_comp m d).symm.trans ((congrArg L.map h).trans (L.map_comp c n)))

include hab in
/-- A compatible square of sheaves gives a compatible square of comparisons. -/
theorem sectionBaseChange_naturality
    (w : (sectionModule B Y (z.map f.hom) hF).obj.obj.obj.V) :
    sectionBaseChange B f z hG hG' v
        ((sectionModuleMap B hF hG a (z.map f.hom)).hom.hom.hom.hom w) =
      (sectionModuleMap B hF' hG' b z).hom.hom.hom.hom
        (sectionBaseChange B f z hF hF' u w) := by
  have he := baseChange_square B f z hF hF' u hG hG' v a b hab
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.hom.hom.hom) he) w

end EtaleCohomology.Families
