/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The degree-zero adjunction for the edge map

Transpose a morphism to the direct image, allowing for the two unit
isomorphisms identifying the inverse image of the representing object
and the degree-zero derived functor.
-/

@[expose] public noncomputable section

universe w v u u'

open CategoryTheory CategoryTheory.Abelian

namespace EtaleCohomology.Families

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {D : Type u'} [Category.{w} D] [Abelian D]
    {L : D ⥤ C} {R T : C ⥤ D} [L.Additive]
    (adj : L ⊣ R) {U : C} {V : D} (e : L.obj V ≅ U)
    (z : ∀ K, R.obj K ⟶ T.obj K) [∀ K, IsIso (z K)]

/-- Transport a degree-zero extension across the adjunction. -/
def edgeAdjunction (K : C) : Ext.{w} U K 0 ≃+ (V ⟶ T.obj K) where
  toFun x := adj.homEquiv _ _ (e.hom ≫ Ext.addEquiv₀ x) ≫ z K
  invFun y := Ext.addEquiv₀.symm (e.inv ≫ (adj.homEquiv _ _).symm (y ≫ inv (z K)))
  left_inv x := by
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply,
      Iso.inv_hom_id_assoc, AddEquiv.symm_apply_apply]
  right_inv y := by
    simp only [AddEquiv.apply_symm_apply, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  map_add' x y := by
    rw [map_add, Preadditive.comp_add, Adjunction.homAddEquiv_add, Preadditive.add_comp]

/-- If the degree-zero comparison is natural, so is the transpose. -/
theorem edgeAdjunction_naturality {K M : C} (a : K ⟶ M)
    (h : R.map a ≫ z M = z K ≫ T.map a) (x : Ext.{w} U K 0) :
    edgeAdjunction adj e z M (x.comp (Ext.mk₀ a) rfl) =
      edgeAdjunction adj e z K x ≫ T.map a := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  change edgeAdjunction adj e z M ((Ext.mk₀ f).comp (Ext.mk₀ a) rfl) = _
  rw [Ext.mk₀_comp_mk₀]
  change adj.homEquiv _ _ (e.hom ≫ Ext.addEquiv₀ (Ext.addEquiv₀.symm (f ≫ a))) ≫ z M =
    (adj.homEquiv _ _ (e.hom ≫ Ext.addEquiv₀ (Ext.addEquiv₀.symm f)) ≫ z K) ≫ _
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← Category.assoc,
    Adjunction.homEquiv_naturality_right, Category.assoc, h, Category.assoc]

end

open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The canonical comparison in degree zero is the ordinary adjunction. -/
def edgeZeroEquiv (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) :
    Sheaf.H.{u + 1} K 0 ≃+
      (sectionSource Y ⟶ ((smallEtalePushforwardAb g).rightDerived 0).obj K) :=
  edgeAdjunction (U := sectionSource X) (V := sectionSource Y)
    (T := (smallEtalePushforwardAb g).rightDerived 0) (smallEtaleAdjunctionAb g)
    ((smallEtalePullbackAbConstantIso g).app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (zeroUnit g) K

/-- Coefficient naturality of the comparison in degree zero. -/
theorem edgeZeroEquiv_naturality {K M : Sheaf (smallEtaleTopology X) Ab.{u + 1}} (a : K ⟶ M)
    (x : Sheaf.H.{u + 1} K 0) :
    edgeZeroEquiv g M (x.comp (Ext.mk₀ a) rfl) =
      edgeZeroEquiv g K x ≫ ((smallEtalePushforwardAb g).rightDerived 0).map a :=
  edgeAdjunction_naturality (U := sectionSource X) (V := sectionSource Y)
    (T := (smallEtalePushforwardAb g).rightDerived 0) (smallEtaleAdjunctionAb g)
    ((smallEtalePullbackAbConstantIso g).app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (zeroUnit g)
    a (zeroUnit_naturality g a) x

end EtaleCohomology.Families
