/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.TransportComposition
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Ext transport across a square of exact functors

The Ext adjunction after precomposition gives transport along the
adjoint arrow. In a square of exact functors, compatibility of those
arrows suffices for compatibility of the induced maps on Ext.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

namespace EtaleHomotopy.ExactTower.Comparison

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasExt.{u} A] [HasExt.{u} B] [HasExt.{u} C] [HasExt.{u} D]
  {L : A ⥤ B} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {X F : A} {Y : B} {n : ℕ}

/-- Composing the Ext adjunction with precomposition by a degree-zero
class is transport by the adjoint morphism. -/
theorem transport_homEquiv {G : B ⥤ A} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (a : G ⊣ L) (h : G.obj Y ⟶ X) (x : Ext.{u} X F n) :
    a.extEquiv ((Ext.mk₀ h).comp x (zero_add n)) = transport (a.homEquiv _ _ h) F n x := by
  rw [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc, Adjunction.homEquiv_unit]
  rfl

variable {G : B ⥤ D} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {M : A ⥤ C} [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  {N : C ⥤ D} [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  {Z : C} {W : D}

/-- Compatibility of the four comparison maps yields a commutative square on Ext. -/
theorem transport_square (α : L ⋙ G ⟶ M ⋙ N)
    (φ : Y ⟶ L.obj X) (ψ : W ⟶ G.obj Y) (χ : Z ⟶ M.obj X) (δ : W ⟶ N.obj Z)
    (h : ψ ≫ G.map φ ≫ α.app X = δ ≫ N.map χ) (x : Ext.{u} X F n) :
    (transport ψ (L.obj F) n (transport φ F n x)).comp (Ext.mk₀ (α.app F)) (add_zero n) =
      transport δ (M.obj F) n (transport χ F n x) := by
  rw [← transport_transport]
  exact transport_comp α χ δ _ ((Category.assoc _ _ _).trans h) x

end EtaleHomotopy.ExactTower.Comparison
