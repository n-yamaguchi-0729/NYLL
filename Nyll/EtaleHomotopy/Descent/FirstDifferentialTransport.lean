/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.TransportSquare

/-!
# Additivity in the first variable of Ext transport

For a fixed exact functor, the map on Ext is additive as a function
of the comparison map. This makes it possible to transport the
alternating boundary before evaluating on a cohomology class.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

namespace EtaleHomotopy.ExactTower.Comparison

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasExt.{u} A] [HasExt.{u} B] (L : A ⥤ B) [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (X F : A) (Y : B) (n : ℕ)

/-- The comparison morphism acts additively on Ext. -/
def transportSource : (Y ⟶ L.obj X) →+
    (AddCommGrpCat.of (Ext.{u} X F n) ⟶ AddCommGrpCat.of (Ext.{u} Y (L.obj F) n)) :=
  AddMonoidHom.mk' (fun φ => AddCommGrpCat.ofHom (transport φ F n)) (by
    intro φ ψ
    apply ConcreteCategory.hom_ext
    intro x
    change (Ext.mk₀ (φ + ψ)).comp (x.mapExactFunctor L) (zero_add n) =
      (Ext.mk₀ φ).comp (x.mapExactFunctor L) (zero_add n) +
        (Ext.mk₀ ψ).comp (x.mapExactFunctor L) (zero_add n)
    rw [Ext.mk₀_add, Ext.add_comp])

variable {X Y} {W : A}

/-- Precomposition can be performed on the comparison morphism itself. -/
theorem transportSource_precomp (φ : Y ⟶ L.obj W) (g : W ⟶ X) :
    AddCommGrpCat.ofHom ((Ext.mk₀.{u} g).precomp F (zero_add n)) ≫
      transportSource L W F Y n φ = transportSource L X F Y n (φ ≫ L.map g) := by
  apply ConcreteCategory.hom_ext
  intro x
  change (Ext.mk₀ φ).comp (((Ext.mk₀ g).comp x (zero_add n)).mapExactFunctor L) (zero_add n) =
    (Ext.mk₀ (φ ≫ L.map g)).comp (x.mapExactFunctor L) (zero_add n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]

end EtaleHomotopy.ExactTower.Comparison
