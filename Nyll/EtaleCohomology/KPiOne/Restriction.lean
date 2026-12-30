/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.FiniteCoverKilling
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover

/-!
# Killing classes on the small étale site

We work with the usual restriction maps on `Sheaf.H`. Vanishing after
restriction is unchanged by transporting coefficients along an isomorphism.
A finite étale cover killing a class may be pulled back, and consecutive
finite étale covers may be composed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {X Y Z : Scheme.{u}}
variable {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {q : ℕ}

/-- The class becomes zero on pulling back to `Y`. -/
def VanishesOn (x : Sheaf.H.{u + 1} F q) (a : Y ⟶ X) : Prop :=
  etaleCohomologyRestrictionMap.{u, 0, u + 1} a F q x = 0

/-- Killing an individual class by a finite étale surjection. -/
def KilledByFiniteEtale (x : Sheaf.H.{u + 1} F q) : Prop :=
  ∃ (Y : Scheme.{u}) (a : Y ⟶ X), IsFinite a ∧ Etale a ∧ Surjective a ∧ VanishesOn x a

/-- The positive-degree condition for finite constant abelian coefficients. -/
def KillsFiniteConstants (X : Scheme.{u}) : Prop :=
  ∀ (M : AddCommGrpCat.{u + 1}) [Finite M]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    (F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M) →
    ∀ (q : ℕ), 0 < q → ∀ x : Sheaf.H.{u + 1} F q, KilledByFiniteEtale x

variable {x : Sheaf.H.{u + 1} F q} {a : Y ⟶ X}

/-- Restricting in two steps gives the same vanishing test. -/
theorem vanishesOn_restriction_iff (b : Z ⟶ Y) :
    VanishesOn (etaleCohomologyRestrictionMap.{u, 0, u + 1} a F q x) b ↔
      VanishesOn x (b ≫ a) :=
  etaleCohomologyRestrictionMap_restrictionMap_eq_zero_iff a b F x

/-- Any further pullback of a vanishing class vanishes. -/
theorem VanishesOn.comp (h : VanishesOn x a) (b : Z ⟶ Y) :
    VanishesOn x (b ≫ a) :=
  (vanishesOn_restriction_iff b).mp (by unfold VanishesOn at *; rw [h, map_zero])

/-- A change of coefficients by an isomorphism does not affect vanishing. -/
theorem vanishesOn_comp_iso_iff (x : Sheaf.H.{u + 1} F q) (e : F ⟶ G) [IsIso e]
    (a : Y ⟶ X) :
    VanishesOn (x.comp (Ext.mk₀ e) (add_zero q)) a ↔ VanishesOn x a := by
  unfold VanishesOn
  rw [etaleCohomologyRestrictionMap_eq_zero_iff, etaleCohomologyRestrictionMap_eq_zero_iff,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact Stacks.ExtAdjunction.comp_mk₀_eq_zero_iff_of_isIso _ _

/-- Transport a killing cover across an isomorphism of coefficient sheaves. -/
theorem KilledByFiniteEtale.of_comp_iso (e : F ⟶ G) [IsIso e]
    (h : KilledByFiniteEtale (x.comp (Ext.mk₀ e) (add_zero q))) : KilledByFiniteEtale x := by
  obtain ⟨Y, a, ha, he, hs, hx⟩ := h
  exact ⟨Y, a, ha, he, hs, (vanishesOn_comp_iso_iff x e a).mp hx⟩

/-- Pull the killing cover back to the new base. -/
theorem KilledByFiniteEtale.restrict (h : KilledByFiniteEtale x) (a : Y ⟶ X) :
    KilledByFiniteEtale (etaleCohomologyRestrictionMap.{u, 0, u + 1} a F q x) := by
  obtain ⟨Z, b, hb, he, hs, hx⟩ := h
  refine ⟨pullback a b, pullback.fst a b, inferInstance, inferInstance, inferInstance,
    (vanishesOn_restriction_iff _).mpr ?_⟩
  rw [pullback.condition]
  exact hx.comp _

/-- Descend the killing statement through a finite étale cover by composition. -/
theorem KilledByFiniteEtale.of_restriction (a : Y ⟶ X) [IsFinite a] [Etale a] [Surjective a]
    (h : KilledByFiniteEtale (etaleCohomologyRestrictionMap.{u, 0, u + 1} a F q x)) :
    KilledByFiniteEtale x := by
  obtain ⟨Z, b, hb, he, hs, hx⟩ := h
  exact ⟨Z, b ≫ a, inferInstance, inferInstance, inferInstance,
    (vanishesOn_restriction_iff b).mp hx⟩

/-- Pullback of the given constant-sheaf identification. -/
def constantIso (a : Y ⟶ X) {M : AddCommGrpCat.{u + 1}}
    (e : F ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M) :
    (etaleAbelianInverseImage.{u, 0} a).obj F ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M :=
  (etaleAbelianInverseImage.{u, 0} a).mapIso e ≪≫
    (etaleAbelianInverseImageConstantIso.{u, 0} a).app M

end AlgebraicGeometry.EtaleKPiOne
