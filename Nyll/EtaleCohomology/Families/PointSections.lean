/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LocalSystemRestriction

/-!
# Sections at a geometric point

A local system on the spectrum of a separably closed field has trivial
monodromy. Reading off the value of a section there, then using inverse
image of representations, gives the underlying group of the original
representation. We retain naturality even for morphisms between sheaves
with different exponents.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

section Invariants

variable (G : Type v) [Group G] [TopologicalSpace G]

/-- Forget the action and the finiteness proof on a finite continuous module. -/
abbrev forgetMonodromy :
    (ContinuousGAddCommGrp.isFinite.{v, w} G).FullSubcategory ⥤ AddCommGrpCat.{w} :=
  (ContinuousGAddCommGrp.isFinite G).ι ⋙ ContinuousGAddCommGrp.toAction G ⋙
    Action.forget AddCommGrpCat.{w} G

/-- Over a point with trivial fundamental group, evaluation on sections
of any finite module is an isomorphism. -/
def trivialInvariants [Subsingleton G] :
    ContinuousGAddCommGrp.finiteInvariants.{w, v} G ≅ forgetMonodromy G :=
  NatIso.ofComponents (fun M =>
    AddEquiv.toAddCommGrpIso
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun g => by
          rw [Subsingleton.elim g 1, map_one]
          rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }) (fun _ => rfl)

end Invariants

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme}
    [ConnectedSpace X.obj] [ConnectedSpace Y.obj]
    {F G : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}

/-- Equivariance of the map on sections under the description by invariants. -/
theorem invariantSections_naturality (x : GeometricPoint X.obj)
    (hF : IsFiniteSystem B X F) (hG : IsFiniteSystem B X G)
    (a : F ⟶ G) (s : sectionSource X.obj ⟶ F) :
    invariantSections B X x hG (s ≫ a) =
      (ContinuousGAddCommGrp.finiteInvariants _).map
        (sectionModuleMap B hF hG a x) (invariantSections B X x hF s) := by
  let e := finiteLocallyConstantAbelianSectionsIsoInvariants
    (SmallEtale.topology B X.obj X.property) (SmallEtale.finalIsTerminal B X.obj X.property)
    (EtaleFundamentalGroup X.obj x) (geometricFibreSetEquivalence B X x)
  let m : boundedSystem B hF ⟶ boundedSystem B hG := ObjectProperty.homMk
    ((toBoundedSite B X Ab.{u + 1}).map a)
  change e.inv.app (boundedSystem B hG) (boundedSections B X G (s ≫ a)) = _
  rw [boundedSections_naturality]
  exact ConcreteCategory.congr_hom (e.inv.naturality m) (boundedSections B X F s)

variable (f : Y ⟶ X) (y : GeometricPoint Y.obj)
    [Subsingleton (EtaleFundamentalGroup Y.obj y)]

/-- The sections over the point, as an additive group with the original
monodromy action available on its target. -/
def pointSections (hF : IsFiniteSystem B X F) :
    (sectionSource Y.obj ⟶ (smallEtalePullbackAb f.hom).obj F) ≃+
      (sectionModule B X (y.map f.hom) hF).obj.obj.obj.V :=
  (invariantSections B Y y (isFiniteSystem_pullback B f hF)).trans
    (((trivialInvariants (EtaleFundamentalGroup Y.obj y)).app _ ≪≫
      (forgetMonodromy _).mapIso
        (sectionModulePullbackIso B f y hF).symm).addCommGroupIsoToAddEquiv)

/-- Reading the value of a section commutes with all coefficient morphisms. -/
theorem pointSections_naturality (hF : IsFiniteSystem B X F)
    (hG : IsFiniteSystem B X G) (a : F ⟶ G)
    (s : sectionSource Y.obj ⟶ (smallEtalePullbackAb f.hom).obj F) :
    pointSections B f y hG (s ≫ (smallEtalePullbackAb f.hom).map a) =
      (sectionModuleMap B hF hG a (y.map f.hom)).hom.hom.hom.hom
        (pointSections B f y hF s) := by
  let e := trivialInvariants (EtaleFundamentalGroup Y.obj y)
  let w := forgetMonodromy (EtaleFundamentalGroup Y.obj y)
  let a' := sectionModuleMap B (isFiniteSystem_pullback B f hF)
    (isFiniteSystem_pullback B f hG) ((smallEtalePullbackAb f.hom).map a) y
  let b := (ContinuousGAddCommGrp.resIsFinite (etaleFundamentalGroupMap f.hom y)).map
    (sectionModuleMap B hF hG a (y.map f.hom))
  let i := sectionModulePullbackIso B f y hF
  let j := sectionModulePullbackIso B f y hG
  have hh : i.inv ≫ b = a' ≫ j.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact sectionModulePullbackIso_naturality B f y hF hG a
  have hn := e.hom.naturality a'
  have hw := congrArg w.map hh
  simp only [Functor.map_comp] at hw
  have hc : (ContinuousGAddCommGrp.finiteInvariants _).map a' ≫ e.hom.app _ ≫ w.map j.inv =
      (e.hom.app _ ≫ w.map i.inv) ≫ w.map b := by
    rw [← Category.assoc, hn, Category.assoc, Category.assoc, hw]
  have ht := invariantSections_naturality B y (isFiniteSystem_pullback B f hF)
    (isFiniteSystem_pullback B f hG) ((smallEtalePullbackAb f.hom).map a) s
  exact (congrArg (fun u => (e.hom.app _ ≫ w.map j.inv) u) ht).trans
    (ConcreteCategory.congr_hom hc (invariantSections B Y y (isFiniteSystem_pullback B f hF) s))

end EtaleCohomology.Families
