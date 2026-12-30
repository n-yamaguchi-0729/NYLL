/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeConstant
public import Nyll.EtaleHomotopy.Comparison.BaseChangeSection
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialStage

/-!
# Descent of a degree-zero class and pullback of sections

An étale cohomology class of degree zero is represented by a morphism
from the constant integer sheaf. Its image in the cochain complex of a
hypercover is the restriction of that section to the vertex open.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open HomologicalComplex
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  (U : SimplicialHypercover X) (F : AbelianSheaf X)

/-- Direct passage from degree-zero étale cohomology to a diagonal class. -/
def sectionZeroIso :
    (cohomology X 0).obj F ≅ ((sectionCochains F.obj).obj (op U)).homology 0 :=
  (cohomologyZeroIsoGamma X).app F ≪≫ U.sectionCochainsZeroIso F

variable {F} (a : (constantSheaf (etaleTopology X) _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ F)

/-- The class of a section in the cohomology of the diagonal. -/
def sectionZeroClass : (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
    ((sectionCochains F.obj).obj (op U)).homology 0 :=
  wholeCochainsHomEquiv _ F a ≫ homologyMap (U.sectionAugmentation F) 0

theorem sectionZeroClass_ι :
    U.sectionZeroClass a ≫ ((sectionCochains F.obj).obj (op U)).isoHomologyπ₀.inv ≫
        ((sectionCochains F.obj).obj (op U)).iCycles 0 =
      (integerSection a).app (op U.vertexOpen) := by
  let c : Cone F.obj := ⟨(AddCommGrpCat.of (ULift.{u + 1} ℤ)), integerSection a⟩
  unfold sectionZeroClass
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality_assoc, cyclesMap_i]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (U.sectionAugmentation F).f 0)
      (Sections.vertexClass_ι F.obj (integerSection a)))).trans
        (c.w (U.diagonalAugmentation.app (op ⦋0⦌)).op)

theorem sectionZeroIso_apply_mk₀ :
    (U.sectionZeroIso F).hom (Ext.mk₀ a) =
      AddCommGrpCat.uliftZMultiplesAddEquiv _ (U.sectionZeroClass a) := by
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let b := (constantSheafΓAdj (etaleTopology X) Ab.{u + 1}).homEquiv R F
  have h : cohomologyZeroEquiv F (Ext.mk₀ a) =
      AddCommGrpCat.uliftZMultiplesAddEquiv _ (b a) :=
    congrArg (fun g ↦ AddCommGrpCat.uliftZMultiplesAddEquiv _ (b g))
      (Ext.homEquiv₀.{u + 1}.apply_symm_apply a)
  have k : b a ≫ wholeCochainsZeroHom F = wholeCochainsHomEquiv R F a :=
    (comp_wholeCochainsZeroHom F (b a)).trans
      (congrArg (wholeCochainsHomEquiv R F) (b.symm_apply_apply a))
  change (U.sectionCochainsZeroIso F).hom (cohomologyZeroEquiv F (Ext.mk₀ a)) = _
  rw [h]
  exact congrArg (fun g ↦ AddCommGrpCat.uliftZMultiplesAddEquiv _
    (g ≫ homologyMap (U.sectionAugmentation F) 0)) k

variable {U} {V : SimplicialHypercover Y} (φ : V.Hom U f)

private theorem homologyMap_ι_zero {R : Ab.{u + 1}} {K L : CochainComplex Ab.{u + 1} ℕ}
    (b : R ⟶ K.homology 0) (p : K ⟶ L) :
    (b ≫ homologyMap p 0) ≫ L.isoHomologyπ₀.inv ≫ L.iCycles 0 =
      (b ≫ K.isoHomologyπ₀.inv ≫ K.iCycles 0) ≫ p.f 0 := by
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality_assoc, cyclesMap_i,
    Category.assoc b (K.isoHomologyπ₀.inv ≫ K.iCycles 0), Category.assoc]

theorem Hom.sectionZeroClass_pullback :
    U.sectionZeroClass a ≫ homologyMap
        (φ.pullSectionCochains ((siteAdjunction f _).unit.app F).hom) 0 =
      V.sectionZeroClass ((pullbackIntegers f).hom ≫ (inverseImage f).map a) := by
  let G := (inverseImage f).obj F
  let K := (sectionCochains G.obj).obj (op V)
  apply (cancel_mono (K.isoHomologyπ₀.inv ≫ K.iCycles 0)).mp
  refine (homologyMap_ι_zero (U.sectionZeroClass a)
    (φ.pullSectionCochains ((siteAdjunction f _).unit.app F).hom)).trans ?_
  exact ((congrArg (· ≫ (φ.pullSectionCochains ((siteAdjunction f _).unit.app F).hom).f 0)
    (U.sectionZeroClass_ι a)).trans
      (integerSection_pullback_app f a (φ.diagonalBaseMap (op ⦋0⦌))).symm).trans
        (V.sectionZeroClass_ι _).symm

/-- The comparison in degree zero respects the action of an arbitrary
map of hypercovers over its map of base schemes. -/
theorem Hom.sectionZeroIso_pullback (F : AbelianSheaf X) :
    (U.sectionZeroIso F).hom ≫ homologyMap
        (φ.pullSectionCochains ((siteAdjunction f _).unit.app F).hom) 0 =
      (cohomologyPullback f 0).app F ≫ (V.sectionZeroIso ((inverseImage f).obj F)).hom := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective.{u + 1} _ _).surjective x
  have h : (cohomologyPullback f 0).app F (Ext.mk₀ b) =
      Ext.mk₀ ((pullbackIntegers f).hom ≫ (inverseImage f).map b) := by
    change (Ext.mk₀ (pullbackIntegers f).hom).comp
      (Ext.mapExactFunctor (inverseImage f) (Ext.mk₀ b)) (zero_add 0) = _
    erw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  let p := homologyMap (φ.pullSectionCochains ((siteAdjunction f _).unit.app F).hom) 0
  let q := (V.sectionZeroIso ((inverseImage f).obj F)).hom
  refine (congrArg (fun y ↦ p y) (U.sectionZeroIso_apply_mk₀ b)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun y ↦ q y) h).trans (V.sectionZeroIso_apply_mk₀ _)).symm
  exact congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _) (φ.sectionZeroClass_pullback b)

end EtaleHomotopy.SimplicialHypercover
