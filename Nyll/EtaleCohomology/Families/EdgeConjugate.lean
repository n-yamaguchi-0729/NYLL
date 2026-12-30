/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeAction
public import StacksFrontier.CategoryTheory.Abelian.ExtUnitAction

/-!
# Transporting the edge action at constant coefficients

It is enough for the comparison to be invertible at the coefficient
object. The endomorphism of graded direct images itself is still a
morphism of sheaves on the base.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ExtUnitAction
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {Z T : Scheme.{u}} (h : T ⟶ Z)

private theorem edgeMap_remove_iso {A E : Sheaf T.smallEtaleTopology Ab.{u + 1}}
    (v : A ⟶ E) [IsIso v] (i : ℕ) (z : Sheaf.H.{u + 1} E i)
    (s : sectionSource Z ⟶ ((smallEtalePushforwardAb h).rightDerived i).obj A)
    (hs : edgeMap h i E z = s ≫ ((smallEtalePushforwardAb h).rightDerived i).map v) :
    edgeMap h i A (z.comp (Ext.mk₀ (inv v)) (add_zero i)) = s := by
  rw [edgeMap_naturality, hs, Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem edgeMap_sandwich {A E : Sheaf T.smallEtaleTopology Ab.{u + 1}}
    (v : A ⟶ E) [IsIso v] {i j : ℕ} (z : Sheaf.H.{u + 1} E i) (x : Ext.{u + 1} A A j) :
    edgeMap h (i + j) E (z.comp (sandwich (inv v) x v) rfl) =
      edgeMap h (i + j) A ((z.comp (Ext.mk₀ (inv v)) (add_zero i)).comp x rfl) ≫
        ((smallEtalePushforwardAb h).rightDerived (i + j)).map v := by
  rw [sandwich, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero, edgeMap_naturality]

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The same direct image morphism computes the action on a fibre
presented by any isomorphism with the inverse image. -/
theorem exists_directImageAction_of_iso
    {A : Sheaf X.smallEtaleTopology Ab.{u + 1}}
    (i : ℕ) {j : ℕ} (x : Ext.{u + 1} A A j) :
    ∃ φ : ((smallEtalePushforwardAb g).rightDerived i).obj A ⟶
        ((smallEtalePushforwardAb g).rightDerived (i + j)).obj A,
    ∀ {Z T : Scheme.{u}} (b : Z ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X) (w : h ≫ b = e ≫ g)
      {E : Sheaf T.smallEtaleTopology Ab.{u + 1}} (v : (smallEtalePullbackAb e).obj A ⟶ E)
      [IsIso v] (z : Sheaf.H.{u + 1} E i)
      (s : sectionSource Z ⟶ (smallEtalePullbackAb b).obj
        (((smallEtalePushforwardAb g).rightDerived i).obj A)),
      edgeMap h i E z = s ≫ (higherBaseChangeMapAb b g h e w i).app A ≫
        ((smallEtalePushforwardAb h).rightDerived i).map v →
      edgeMap h (i + j) E
        (z.comp (sandwich (inv v) (x.mapExactFunctor (smallEtalePullbackAb e)) v) rfl) =
      s ≫ (smallEtalePullbackAb b).map φ ≫ (higherBaseChangeMapAb b g h e w (i + j)).app A ≫
        ((smallEtalePushforwardAb h).rightDerived (i + j)).map v := by
  obtain ⟨φ, hφ⟩ := exists_directImageAction g i x rfl
  refine ⟨φ, ?_⟩
  intro Z T b h e w E v _ z s hs
  rw [← Category.assoc] at hs
  rw [edgeMap_sandwich, hφ b h e w _ s (edgeMap_remove_iso h v i z _ hs),
    Category.assoc, Category.assoc]

end EtaleCohomology.Families
