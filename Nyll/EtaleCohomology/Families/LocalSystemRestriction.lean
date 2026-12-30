/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.BoundedSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BaseChangeRepresentable
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteBaseChangeRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantLimitCategory

/-!
# Inverse image of finite local systems

For sheaves on the original small étale site the comparison with
restricted monodromy factors through the bounded site. This formulation
uses the same inverse image as the edge square.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : Y ⟶ X)
    {F G : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}

/-- Inverse image commutes with restriction to the bounded étale site. -/
def restrictionIso :=
  SmallEtale.restrictionPullbackBaseChangeIso B AddCommGrpCat.{u + 1} f
    (smallEtaleAdjunctionAb (B.inclusion.map f))
    (Functor.sheafAdjunctionContinuous _ _ _ _)

/-- Pulling back a finite local system along a scheme map preserves
finite local constancy on the bounded site. -/
theorem isFiniteSystem_pullback (hF : IsFiniteSystem B X F) :
    IsFiniteSystem B Y ((smallEtalePullbackAb (B.inclusion.map f)).obj F) :=
  IsFiniteLocallyConstant.of_iso _ ((restrictionIso B f).app F)
    ((finiteLocallyConstantAbelianSheafPullback B f).obj ⟨_, hF⟩).property

/-- A finite local system viewed as an object of the category on the
bounded site. -/
abbrev boundedSystem (hF : IsFiniteSystem B X F) :
    (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
      (SmallEtale.topology B X.obj X.property)).FullSubcategory :=
  ⟨(toBoundedSite B X Ab.{u + 1}).obj F, hF⟩

/-- The comparison on the full subcategory of finite local systems. -/
def boundedPullbackIso (hF : IsFiniteSystem B X F) :
    (finiteLocallyConstantAbelianSheafPullback B f).obj (boundedSystem B hF) ≅
      boundedSystem B (isFiniteSystem_pullback B f hF) :=
  ObjectProperty.isoMk _ ((restrictionIso B f).app F)

variable [ConnectedSpace X.obj] [ConnectedSpace Y.obj] (y : GeometricPoint Y.obj)

/-- The pullback square of Tag 0DV6 for the explicit geometric fibre
equivalence. Transport the set-valued comparison to group objects before
associating the equivalences. -/
def geometricFibrePullbackIso :
    (geometricFibreAbelianEquivalence B X (y.map f.hom)).functor ⋙
        ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom y) ≅
      finiteLocallyConstantAbelianSheafPullback B f ⋙
        (geometricFibreAbelianEquivalence B Y y).functor := by
  let a := (nonempty_finiteLocallyConstantSetsEquivalence'_pullbackIso B f y).some
  let X' := SmallEtale.topology B X.obj X.property
  let Y' := SmallEtale.topology B Y.obj Y.property
  have h : ∀ A : Sheaf X' (Type (u + 1)), isFiniteLocallyConstantSetSheaf.{u, u + 1, u + 1} X' A →
      isFiniteLocallyConstantSetSheaf.{u, u + 1, u + 1} Y'
        ((smallEtaleSheafPullbackType B f).obj A) :=
    fun A hA => isFiniteLocallyConstant_sheafPullback _ _ (smallEtaleBaseChange B f) A hA
  let t := Stacks.Sites.AbelianPullback.internalSheafPullbackSquare.{u + 1}
    (smallEtaleBaseChange B f) X' Y'
  exact @finiteLocallyConstantAbelianPullbackSquare.{u, u + 1, u + 1}
    _ _ _ _ X' Y' _ _ _ _ _ _ _ _ (etaleFundamentalGroupMap f.hom y)
    (smallEtaleSheafPullbackType B f) inferInstance
    ((smallEtaleBaseChange B f).sheafPullback AddCommGrpCat.{u + 1} X' Y') h
    (geometricFibreSetEquivalence B X (y.map f.hom)) (geometricFibreSetEquivalence B Y y)
    (finiteLocallyConstantSheafPullback B f) (Iso.refl _)
    (finiteLocallyConstantAbelianSheafPullback B f) (Iso.refl _) t a

/-- Comparison at a geometric point. Restricting the representation
agrees with taking the representation of the pulled-back sheaf. -/
def sectionModulePullbackIso (hF : IsFiniteSystem B X F) :
    (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom y)).obj
        (sectionModule B X (y.map f.hom) hF) ≅
      sectionModule B Y y (isFiniteSystem_pullback B f hF) :=
  (geometricFibrePullbackIso B f y).app
      (boundedSystem B hF) ≪≫
    (geometricFibreAbelianEquivalence B Y y).functor.mapIso
      (boundedPullbackIso B f hF)

/-- Morphisms of local systems induce equivariant morphisms on sections
at a geometric point. -/
abbrev sectionModuleMap (hF : IsFiniteSystem B X F) (hG : IsFiniteSystem B X G) (a : F ⟶ G)
    (x : GeometricPoint X.obj) :
    sectionModule B X x hF ⟶ sectionModule B X x hG :=
  (geometricFibreAbelianEquivalence B X x).functor.map
    (ObjectProperty.homMk ((toBoundedSite B X Ab.{u + 1}).map a))

private theorem comp_iso_naturality {C C' D D' : Type*}
    [Category* C] [Category* C'] [Category* D] [Category* D']
    (L : C ⥤ D) (R : C' ⥤ D') (t : C ⥤ C') (r : D ⥤ D')
    (φ : L ⋙ r ≅ t ⋙ R) {X Y : C} {A B : C'} (m : X ⟶ Y) (n : A ⟶ B)
    (i : t.obj X ≅ A) (j : t.obj Y ≅ B) (h : t.map m ≫ j.hom = i.hom ≫ n) :
    r.map (L.map m) ≫ (φ.app Y ≪≫ R.mapIso j).hom =
      (φ.app X ≪≫ R.mapIso i).hom ≫ R.map n := by
  change (L ⋙ r).map m ≫ φ.hom.app Y ≫ R.map j.hom =
    (φ.hom.app X ≫ R.map i.hom) ≫ R.map n
  rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
    Functor.comp_map, ← R.map_comp, h, R.map_comp]

/-- The comparison between inverse image and restriction of the
fundamental group action is natural in the sheaf. -/
theorem sectionModulePullbackIso_naturality (hF : IsFiniteSystem B X F)
    (hG : IsFiniteSystem B X G) (a : F ⟶ G) :
    (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom y)).map
        (sectionModuleMap B hF hG a (y.map f.hom)) ≫
      (sectionModulePullbackIso B f y hG).hom =
    (sectionModulePullbackIso B f y hF).hom ≫
      sectionModuleMap B (isFiniteSystem_pullback B f hF) (isFiniteSystem_pullback B f hG)
        ((smallEtalePullbackAb (B.inclusion.map f)).map a) y := by
  let φ := (geometricFibrePullbackIso B f y)
  let d := geometricFibreAbelianEquivalence B Y y
  let m : boundedSystem B hF ⟶ boundedSystem B hG := ObjectProperty.homMk
    ((toBoundedSite B X Ab.{u + 1}).map a)
  let n : boundedSystem B (isFiniteSystem_pullback B f hF) ⟶
      boundedSystem B (isFiniteSystem_pullback B f hG) := ObjectProperty.homMk
    ((toBoundedSite B Y Ab.{u + 1}).map ((smallEtalePullbackAb (B.inclusion.map f)).map a))
  let t := finiteLocallyConstantAbelianSheafPullback B f
  have h : t.map m ≫ (boundedPullbackIso B f hG).hom =
      (boundedPullbackIso B f hF).hom ≫ n := by
    apply ObjectProperty.hom_ext
    exact (restrictionIso B f).hom.naturality a
  exact comp_iso_naturality (geometricFibreAbelianEquivalence B X (y.map f.hom)).functor
    d.functor t (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom y))
    φ m n (boundedPullbackIso B f hF) (boundedPullbackIso B f hG) h

end EtaleCohomology.Families
