/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExtComparison

/-!
# Functoriality of transport on Ext

We compare the maps on Ext induced by exact functors, allowing a
natural transformation between the functors and a comparison map
between the objects in the first variable.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

namespace EtaleHomotopy.ExactTower.Comparison

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [HasExt.{u} A] [HasExt.{u} B] [HasExt.{u} C]
  {L : A ⥤ B} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {X F : A} {Y : B} {n : ℕ}

/-- Changing the exact functor by a natural transformation is equivalent to
changing the comparison map at the source. -/
theorem transport_natTrans {M : A ⥤ B} [M.Additive]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (α : L ⟶ M) (φ : Y ⟶ L.obj X) (x : Ext.{u} X F n) :
    (transport φ F n x).comp (Ext.mk₀ (α.app F)) (add_zero n) =
      transport (φ ≫ α.app X) F n x := by
  change ((Ext.mk₀ φ).comp (x.mapExactFunctor L) (zero_add n)).comp _ (add_zero n) =
    (Ext.mk₀ (φ ≫ α.app X)).comp (x.mapExactFunctor M) (zero_add n)
  rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.mk₀_comp_mk₀_assoc]

/-- Transport with the identity comparison is the identity on Ext. -/
theorem transport_id {M : A ⥤ A} [M.Additive]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (α : M ⟶ 𝟭 _) (φ : X ⟶ M.obj X) (h : φ ≫ α.app X = 𝟙 X) (x : Ext.{u} X F n) :
    (transport φ F n x).comp (Ext.mk₀ (α.app F)) (add_zero n) = x := by
  rw [transport_natTrans α]
  change (Ext.mk₀ (φ ≫ α.app X)).comp (x.mapExactFunctor (𝟭 A)) (zero_add n) = x
  rw [h, Ext.id_mapExactFunctor, Ext.mk₀_id_comp]

variable {G : B ⥤ C} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {Z : C}

/-- Successive transports agree with transport by the composite functor. -/
theorem transport_transport (φ : Y ⟶ L.obj X) (ψ : Z ⟶ G.obj Y) (x : Ext.{u} X F n) :
    transport (L := L ⋙ G) (ψ ≫ G.map φ) F n x =
      transport ψ (L.obj F) n (transport φ F n x) := by
  change (Ext.mk₀ (ψ ≫ G.map φ)).comp (x.mapExactFunctor (L ⋙ G)) (zero_add n) =
    (Ext.mk₀ ψ).comp (((Ext.mk₀ φ).comp (x.mapExactFunctor L) (zero_add n)).mapExactFunctor G)
      (zero_add n)
  rw [Ext.comp_mapExactFunctor, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc]

/-- Transport through a comparison for a composite of exact functors. -/
theorem transport_comp {M : A ⥤ C} [M.Additive]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (α : M ⟶ L ⋙ G) (φ : Y ⟶ L.obj X) (ψ : Z ⟶ G.obj Y) (χ : Z ⟶ M.obj X)
    (h : χ ≫ α.app X = ψ ≫ G.map φ) (x : Ext.{u} X F n) :
    (transport χ F n x).comp (Ext.mk₀ (α.app F)) (add_zero n) =
      transport ψ (L.obj F) n (transport φ F n x) := by
  rw [transport_natTrans α, h]
  exact transport_transport φ ψ x

end EtaleHomotopy.ExactTower.Comparison
