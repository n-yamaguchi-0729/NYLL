/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtTransport
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Transport on the closed term of the open-closed sequence

The right mate of the comparison between the two inverse images is
sufficient. It need not be an isomorphism. We check the unit square
and transport of an arbitrary extension under the adjunction.
-/

@[expose] public noncomputable section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C D : Type*} [Category* C] [Category* D]
    {I : C ⥤ D} {J : D ⥤ C} (i : I ⊣ J)
    {F : C ⥤ C} {H : D ⥤ D} (σ : I ⋙ H ≅ F ⋙ I)

/-- Transport of a sheaf pushed forward along the closed immersion. -/
def closedTransport {Y : D} (v : H.obj Y ⟶ Y) : F.obj (J.obj Y) ⟶ J.obj Y :=
  i.homEquiv _ _ (σ.inv.app _ ≫ H.map (i.counit.app Y) ≫ v)

/-- The defining counit identity. -/
theorem closedTransport_counit {Y : D} (v : H.obj Y ⟶ Y) :
    σ.hom.app (J.obj Y) ≫ I.map (closedTransport i σ v) ≫ i.counit.app Y =
      H.map (i.counit.app Y) ≫ v := by
  have h := (i.homEquiv (F.obj (J.obj Y)) Y).symm_apply_apply
    (σ.inv.app (J.obj Y) ≫ H.map (i.counit.app Y) ≫ v)
  rw [i.homEquiv_counit] at h
  unfold closedTransport
  rw [h, Iso.hom_inv_id_app_assoc]

/-- The adjunction unit commutes with transport. -/
theorem closedTransport_unit {X : C} (u : F.obj X ⟶ X) :
    F.map (i.unit.app X) ≫ closedTransport i σ (σ.hom.app X ≫ I.map u) =
      u ≫ i.unit.app X := by
  apply (i.homEquiv _ _).symm.injective
  unfold closedTransport
  rw [i.homEquiv_naturality_left_symm]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, i.homEquiv_counit,
    I.map_comp, Category.assoc, i.left_triangle_components, Category.comp_id]
  have h := σ.inv.naturality (i.unit.app X)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc (H.map _),
    ← H.map_comp, i.left_triangle_components, H.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]

variable [Abelian C] [Abelian D] [HasExt.{a} C] [HasExt.{b} D] [EnoughInjectives D]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Transport of the class on the closed part gives transport of its
representative before applying the Ext adjunction. -/
theorem transportsExt_of_closed {X : C} {Y : D} {m : ℕ}
    (u : F.obj X ⟶ X) (v : H.obj Y ⟶ Y) (x y : Ext.{a} X (J.obj Y) m)
    (h : TransportsExt H (σ.hom.app X ≫ I.map u) v
      (extMap i X Y m x) (extMap i X Y m y)) :
    TransportsExt F u (closedTransport i σ v) x y := by
  unfold TransportsExt at h ⊢
  apply (extMap_bijective i _ Y m).injective
  apply (precomp_mk₀_bijective_of_isIso (Z := Y) (σ.hom.app X) m).injective
  have he := Ext.mapExactFunctor_comp_mk₀_natTransApp x σ.hom
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at he
  simp only [precomp_apply, extMap_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc] at h ⊢
  rw [← Ext.comp_assoc_of_third_deg_zero, ← he, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, closedTransport_counit]
  exact h

end EtaleCohomology.Duality
