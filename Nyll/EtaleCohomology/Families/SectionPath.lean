/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.PointSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BasePointChangeEquivalence

/-!
# Paths for finite local systems

A single étale path gives isomorphisms of all finite monodromy modules,
natural in all morphisms of finite systems. In particular this applies
both to changes of the coefficient level and to maps between direct
images of different degrees.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) {Y : B.Scheme} [ConnectedSpace Y.obj]
    {x x' : GeometricPoint Y.obj} (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x')
    {F G : Sheaf Y.obj.smallEtaleTopology Ab.{u + 1}}

/-- Change of base point in the category of finite monodromy modules. -/
def sectionPathIso (hF : IsFiniteSystem B Y F) :
    (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupBasePointHom t)).obj
      (sectionModule B Y x hF) ≅ sectionModule B Y x' hF :=
  (finiteLocallyConstantAbelianSheafEquivalenceBasePointIso B Y t).app (boundedSystem B hF)

/-- The underlying additive comparison between fibres. -/
def sectionPath (hF : IsFiniteSystem B Y F) :
    (sectionModule B Y x hF).obj.obj.obj.V ≃+ (sectionModule B Y x' hF).obj.obj.obj.V :=
  ((forgetMonodromy _).mapIso
    (sectionPathIso B t hF)).addCommGroupIsoToAddEquiv

/-- The path intertwines the two fundamental group actions. -/
theorem sectionPath_action (hF : IsFiniteSystem B Y F)
    (g : EtaleFundamentalGroup Y.obj x') (v : (sectionModule B Y x hF).obj.obj.obj.V) :
    sectionPath B t hF (((sectionModule B Y x hF).obj.obj.obj.ρ
        (etaleFundamentalGroupBasePointHom t g)).asHom v) =
      ((sectionModule B Y x' hF).obj.obj.obj.ρ g).asHom (sectionPath B t hF v) :=
  ConcreteCategory.congr_hom ((sectionPathIso B t hF).hom.hom.hom.hom.comm g) v

/-- The same path transports maps of systems to maps of fibres. -/
theorem sectionPath_naturality (hF : IsFiniteSystem B Y F) (hG : IsFiniteSystem B Y G)
    (a : F ⟶ G) (v : (sectionModule B Y x hF).obj.obj.obj.V) :
    sectionPath B t hG ((sectionModuleMap B hF hG a x).hom.hom.hom.hom v) =
      (sectionModuleMap B hF hG a x').hom.hom.hom.hom (sectionPath B t hF v) := by
  let m : boundedSystem B hF ⟶ boundedSystem B hG := ObjectProperty.homMk
    ((toBoundedSite B Y Ab.{u + 1}).map a)
  have he := (finiteLocallyConstantAbelianSheafEquivalenceBasePointIso B Y t).hom.naturality m
  exact ConcreteCategory.congr_hom (congrArg (fun z => z.hom.hom.hom.hom) he) v

end EtaleCohomology.Families
