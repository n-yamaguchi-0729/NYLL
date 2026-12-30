/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtTransport
public import Nyll.EtaleCohomology.Duality.BoundaryAdjunction

/-!
# Transport on the extension by zero

Restriction detects Ext classes whose first argument comes from the
open. Under the Ext adjunction, restricting the resulting extension
amounts to precomposing with the restriction of the counit.
-/

public section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D] [EnoughInjectives C]
    {L : D ⥤ C} {R : C ⥤ D} (j : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {O : C} [Mono (j.counit.app O)] {m : ℕ}

/-- Restriction of an extension obtained by the Ext adjunction. -/
theorem restriction_extMap (x : Ext.{b} (R.obj O) (R.obj O) m) :
    (extMap j (R.obj O) O m x).mapExactFunctor R =
      (Ext.mk₀ (R.map (j.counit.app O))).comp x (zero_add m) := by
  apply (extMap_bijective j _ O m).injective
  have he : j.counit.app (L.obj (R.obj O)) = L.map (R.map (j.counit.app O)) := by
    apply (cancel_mono (j.counit.app O)).mp
    exact (j.counit.naturality (j.counit.app O)).symm
  rw [extMap_mapExactFunctor, he, extMap_apply, extMap_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

variable {F : C ⥤ C} {G : D ⥤ D}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : R ⋙ G ≅ F ⋙ R)

/-- The square on the extension by zero follows from the square on the
open. The comparison of the inverse images is used only after restriction. -/
theorem transportsExt_of_open [IsIso (j.counit.app (F.obj (L.obj (R.obj O))))]
    (u : F.obj O ⟶ O) (v : F.obj (L.obj (R.obj O)) ⟶ L.obj (R.obj O))
    (hv : F.map (j.counit.app O) ≫ u = v ≫ j.counit.app O)
    (x y : Ext.{b} (R.obj O) (R.obj O) m)
    (h : TransportsExt G (τ.hom.app O ≫ R.map u) (τ.hom.app O ≫ R.map u) x y) :
    TransportsExt F v u (extMap j (R.obj O) O m x) (extMap j (R.obj O) O m y) := by
  unfold TransportsExt at h ⊢
  apply (precomp_mk₀_bijective_of_isIso (Z := O)
    (j.counit.app (F.obj (L.obj (R.obj O)))) m).injective
  rw [precomp_apply, precomp_apply, ← extMap_mapExactFunctor j, ← extMap_mapExactFunctor j]
  apply congrArg (extMap j _ O m)
  apply (precomp_mk₀_bijective_of_isIso (Z := R.obj O)
    (τ.hom.app (L.obj (R.obj O))) m).injective
  have he := Ext.mapExactFunctor_comp_mk₀_natTransApp (extMap j (R.obj O) O m x) τ.hom
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at he
  have hh : G.map (R.map (j.counit.app O)) ≫ τ.hom.app O ≫ R.map u =
      τ.hom.app (L.obj (R.obj O)) ≫ R.map v ≫ R.map (j.counit.app O) := by
    have hn := τ.hom.naturality (j.counit.app O)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn
    rw [← Category.assoc, hn, Category.assoc, ← R.map_comp, hv, R.map_comp]
  rw [precomp_apply, precomp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← he,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, restriction_extMap, restriction_extMap,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, h,
    Ext.mk₀_comp_mk₀_assoc, hh, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, Category.assoc]

end EtaleCohomology.Duality
