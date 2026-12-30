/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairingDualizing

/-!
# Ext from a sheaf with open support

Postcomposing an extension with the counit of a fully faithful exact
left adjoint is invertible whenever its source comes from that adjoint.
For extension by zero this identifies the two choices of dualizing
object used in duality on the open and on the ambient scheme.
-/

public section

universe w w'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction

namespace EtaleCohomology.Duality

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{w} C] [HasExt.{w'} D] [EnoughInjectives D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

include adj

/-- Postcomposition with a morphism that becomes invertible after
restriction, tested on a sheaf coming from the open. -/
theorem bijective_postcomp_of_isIso_map (A : C) {U V : D}
    (v : U ⟶ V) [IsIso (R.map v)] (n : ℕ) :
    Function.Bijective (fun x : Ext.{w'} (L.obj A) U n => x.comp (Ext.mk₀ v) (add_zero n)) := by
  have hU := extMap_bijective adj A U n
  have hV := extMap_bijective adj A V n
  have hv := postcomp_mk₀_bijective_of_isIso (X := A) (R.map v) n
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hU.surjective x
    obtain ⟨b, rfl⟩ := hU.surjective y
    apply congrArg (extMap adj A U n)
    apply hv.injective
    apply hV.injective
    rw [postcomp_apply, postcomp_apply, extMap_naturality_mk₀, extMap_naturality_mk₀]
    exact hxy
  · intro y
    obtain ⟨b, rfl⟩ := hV.surjective y
    obtain ⟨a, rfl⟩ := hv.surjective b
    exact ⟨extMap adj A U n a, (extMap_naturality_mk₀ adj A v n a).symm⟩

/-- For extension by zero, extensions into the ambient coefficient
object can be computed using the extension by zero of its restriction. -/
theorem bijective_postcomp_counit [IsIso adj.unit] (A : C) (D₀ : D) (n : ℕ) :
    Function.Bijective (fun x : Ext.{w'} (L.obj A) (L.obj (R.obj D₀)) n =>
      x.comp (Ext.mk₀ (adj.counit.app D₀)) (add_zero n)) := by
  have he : R.map (adj.counit.app D₀) = inv (adj.unit.app (R.obj D₀)) := by
    rw [← cancel_epi (adj.unit.app (R.obj D₀)), adj.right_triangle_components,
      IsIso.hom_inv_id]
    rfl
  have : IsIso (R.map (adj.counit.app D₀)) := he.symm ▸ inferInstanceAs
    (IsIso (inv (adj.unit.app (R.obj D₀))))
  exact bijective_postcomp_of_isIso_map adj A _ n

end EtaleCohomology.Duality
