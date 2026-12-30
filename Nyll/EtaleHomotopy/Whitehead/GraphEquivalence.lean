/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Graph

/-!
# The projection from a graph replacement is a pointed homotopy equivalence

The cofree coordinate can be varied at will, with a homotopy stationary
where it already agrees. In particular one can replace any pointed map
by a monomorphism without changing its class up to an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Graph

open PointedSSet

variable {A X Y : PointedSSet.{u}} (p q : A ⟶ target X Y)

/-- Deform the first coordinate of a product while fixing the second. -/
def deform {U V W : SSet.{u}} (p q : U ⟶ envelope V ⊗ W)
    (h : p ≫ snd _ _ = q ≫ snd _ _) : SSet.Homotopy p q where
  h := lift (Envelope.cylinder (p ≫ fst _ _) (q ≫ fst _ _)) (fst U Δ[1] ≫ p ≫ snd _ _)
  h₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Envelope.cylinder_zero]
      rfl
    · rw [Category.assoc, lift_snd, SSet.ι₀_fst_assoc]
      rfl
  h₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Envelope.cylinder_one]
      rfl
    · rw [Category.assoc, lift_snd, SSet.ι₁_fst_assoc, h]
      rfl
  rel := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

theorem deform_rel {U V W D : SSet.{u}} (p q : U ⟶ envelope V ⊗ W)
    (h : p ≫ snd _ _ = q ≫ snd _ _) (a : D ⟶ U) (e : a ≫ p = a ≫ q) :
    a ▷ Δ[1] ≫ (deform p q h).h = fst D Δ[1] ≫ a ≫ p := by
  have e' : a ≫ p ≫ fst _ _ = a ≫ q ≫ fst _ _ := by
    rw [← Category.assoc, e, Category.assoc]
  dsimp only [deform]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Envelope.cylinder_rel _ _ a e',
      Category.assoc, Category.assoc]
  · rw [Category.assoc, lift_snd, whiskerRight_fst_assoc, Category.assoc, Category.assoc]

/-- Homotopy in the first coordinate, leaving the second coordinate fixed. -/
def homotopy (h : p ≫ projection X Y = q ≫ projection X Y) :
    PointedSSet.Homotopy p q where
  hom := deform (V := X.right) (W := Y.right) p.right q.right (congrArg (Under.forget _).map h)
  marked := (deform_rel (V := X.right) (W := Y.right) p.right q.right
    (congrArg (Under.forget _).map h) A.hom ((Under.w p).trans (Under.w q).symm)).trans
      (congrArg (fun a ↦ fst Δ[0] Δ[1] ≫ a) (Under.w p))

variable (X Y)

/-- The projection is invertible on pointed cylinder homotopy classes. -/
instance : IsIso (quotient.map (projection X Y)) := by
  refine ⟨quotient.map (sectionMap X Y), ?_, ?_⟩
  · rw [← quotient.map_comp, ← quotient.map_id]
    exact (homotopy _ _ (by rw [Category.assoc, sectionMap_projection, Category.comp_id,
      Category.id_comp])).quotient_eq
  · rw [← quotient.map_comp, sectionMap_projection, quotient.map_id]

end EtaleHomotopy.Whitehead.Graph
