/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.BoundedSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiberUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationStalk

/-!
# Equivariance of the comparison of the two étale stalks

Restricting to the bounded neighbourhoods is initial. The induced
comparison of stalks is natural in the abelian sheaf and also commutes
with the action of endomorphisms of the geometric point.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) (Y : B.Scheme) (x : GeometricPoint Y.obj)

/-- The inclusion of bounded étale neighbourhoods induces a natural
isomorphism on stalks of abelian sheaves. -/
def boundedStalkIso :
    toBoundedSite B Y Ab.{u + 1} ⋙
      abelianEtaleStalkFunctor.{u, u + 1} B Y.obj Y.property x ≅
    (Scheme.pointSmallEtale x.hom).sheafFiber (A := Ab.{u + 1}) :=
  NatIso.ofComponents (fun F =>
    Functor.Final.colimitIso (neighborhoodInclusionPublic B Y.obj Y.property x).op
      ((Functor.Elements.π (Scheme.pointSmallEtale x.hom).fiber).op ⋙ F.obj))
    (fun a => (colimit.pre_map
      (Functor.whiskerLeft (Functor.Elements.π (Scheme.pointSmallEtale x.hom).fiber).op a.hom)
      (neighborhoodInclusionPublic B Y.obj Y.property x).op).symm)

variable (F : Sheaf Y.obj.smallEtaleTopology Ab.{u + 1})

private abbrev boundedDiagram :=
  (Functor.Elements.π (geometricPointFiber B Y.obj Y.property x)).op ⋙
    ((toBoundedSite B Y Ab.{u + 1}).obj F).obj

private theorem boundedStalkIso_germ
    (U : (geometricPointFiber B Y.obj Y.property x).Elements) :
    colimit.ι (boundedDiagram B Y x F) (op U) ≫ (boundedStalkIso B Y x).hom.app F =
      (Scheme.pointSmallEtale x.hom).toPresheafFiber
        ((SmallEtale.toEtaleSite B Y.obj Y.property).obj U.obj)
        (Over.homMk U.val.val U.val.property) F.obj :=
  Functor.Final.ι_colimitIso_hom (neighborhoodInclusionPublic B Y.obj Y.property x).op
    ((Functor.Elements.π (Scheme.pointSmallEtale x.hom).fiber).op ⋙ F.obj) (op U)

private theorem germ_action (a : GeometricPoint.Hom x x)
    (U : (geometricPointFiber B Y.obj Y.property x).Elements) :
    colimit.ι (boundedDiagram B Y x F) (op U) ≫
        (geometricPointStalkMap B Y.obj Y.property a Ab.{u + 1}).app
          ((toBoundedSite B Y Ab.{u + 1}).obj F).obj =
      colimit.ι (boundedDiagram B Y x F) (op ((neighborhoodFunctor B Y.obj Y.property a).obj U)) :=
  colimit.ι_pre (boundedDiagram B Y x F) (neighborhoodFunctor B Y.obj Y.property a).op (op U)

private theorem germ_action_full (a : GeometricPoint.Hom x x)
    (U : (geometricPointFiber B Y.obj Y.property x).Elements) :
    (Scheme.pointSmallEtale x.hom).toPresheafFiber
        ((SmallEtale.toEtaleSite B Y.obj Y.property).obj U.obj)
        (Over.homMk U.val.val U.val.property) F.obj ≫
      (GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom Y.obj a)).app F =
    (Scheme.pointSmallEtale x.hom).toPresheafFiber
      ((SmallEtale.toEtaleSite B Y.obj Y.property).obj U.obj)
      ((smallEtalePointHom Y.obj a).hom.app
        ((SmallEtale.toEtaleSite B Y.obj Y.property).obj U.obj)
        (Over.homMk U.val.val U.val.property)) F.obj := by
  change (Scheme.pointSmallEtale x.hom).toPresheafFiber
      ((SmallEtale.toEtaleSite B Y.obj Y.property).obj U.obj)
      (Over.homMk U.val.val U.val.property) F.obj ≫
    (GrothendieckTopology.Point.Hom.presheafFiber (smallEtalePointHom Y.obj a)).app F.obj = _
  rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact (Scheme.pointSmallEtale x.hom).toPresheafFiber_presheafFiberDesc
    (P := F.obj) _ _ _ _

/-- An endomorphism of the point acts compatibly on the two stalks. -/
theorem boundedStalkIso_action (a : GeometricPoint.Hom x x) :
    (geometricPointStalkMap B Y.obj Y.property a Ab.{u + 1}).app
        ((toBoundedSite B Y Ab.{u + 1}).obj F).obj ≫ (boundedStalkIso B Y x).hom.app F =
      (boundedStalkIso B Y x).hom.app F ≫
        (GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom Y.obj a)).app F := by
  apply colimit.hom_ext (F := boundedDiagram B Y x F)
  intro U
  obtain ⟨U⟩ := U
  erw [← Category.assoc, germ_action, boundedStalkIso_germ,
    ← Category.assoc, boundedStalkIso_germ]
  exact (germ_action_full B Y x F a U).symm

end EtaleCohomology.Families
