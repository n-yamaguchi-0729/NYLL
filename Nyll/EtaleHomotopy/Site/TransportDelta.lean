/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SpectralComparison
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Maps of Ext δ-functors along exact functors

Transport along an exact functor followed by precomposition defines
a map on Ext in all degrees. It suffices to check the corresponding
map of ordinary Hom sets to prove invertibility in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactTower.Comparison

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {L : A ⥤ B} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [HasExt.{u} A] [HasExt.{u} B]

/-- Transport of Ext classes commutes with the boundary in the second variable. -/
theorem transport_δ {X : A} {Y : B} (φ : Y ⟶ L.obj X) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) (x : Ext.{u} X S.X₃ n) :
    (transport φ S.X₃ n x).comp (hS.map_of_exact L).extClass rfl =
      transport φ S.X₁ (n + 1) (x.comp hS.extClass rfl) := by
  change ((Ext.mk₀ φ).comp (Ext.mapExactFunctor L x) (zero_add n)).comp
      (hS.map_of_exact L).extClass rfl =
    (Ext.mk₀ φ).comp (Ext.mapExactFunctor L _) (zero_add _)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)

theorem bijective_transport_zero {X : A} {Y : B} (φ : Y ⟶ L.obj X) (F : A)
    (h : Function.Bijective (fun f : X ⟶ F ↦ φ ≫ L.map f)) :
    Function.Bijective (transport.{u} φ F 0) := by
  apply (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective.{u} X F)).mp
  have he : (transport.{u} φ F 0) ∘ Ext.mk₀ =
      Ext.mk₀ ∘ (fun f : X ⟶ F ↦ φ ≫ L.map f) := by
    funext f
    change (Ext.mk₀ φ).comp (Ext.mapExactFunctor L (Ext.mk₀ f)) (zero_add 0) =
      Ext.mk₀ (φ ≫ L.map f)
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rw [he]
  exact (Ext.mk₀_bijective Y (L.obj F)).comp h

variable {X : A} {Y : B}

/-- Transport along an exact functor, with a comparison in the first variable. -/
def transportDelta (φ : Y ⟶ L.obj X) :
    ModuleSheafCohomology.extDeltaFunctor (𝟭 A) X ⟶
      ModuleSheafCohomology.extDeltaFunctor L Y where
  app n :=
    { app F := AddCommGrpCat.ofHom (transport φ F n)
      naturality := fun _ _ g ↦
        ConcreteCategory.hom_ext _ _ (transport_naturality φ g n) }
  comm hS n := ConcreteCategory.hom_ext _ _ (transport_δ φ hS n)

end ExactTower.Comparison

end EtaleHomotopy
