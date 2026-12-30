/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sets.Opens
import Mathlib.Order.CompleteLattice.Basic
import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothAffineLocal

/-! # Detecting joint descent on the affine basis

Use the family of all local solutions of the two lifting equations.
Restriction preserves each equation, hence joint injectivity makes
this family compatible on arbitrary intersections.
-/

public section
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {U V W : X.Opens} (p : Y ⟶ X)

private theorem onRestriction (h : V ≤ U) (x : Γ(X, U)) :
    p.app V (X.presheaf.map (homOfLE h).op x) =
      Y.presheaf.map (homOfLE (p.preimage_mono h)).op (p.app U x) :=
  ConcreteCategory.congr_hom (p.naturality (homOfLE h).op) x

private theorem restrictTwice (h : V ≤ U) (k : W ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE k).op (X.presheaf.map (homOfLE h).op x) =
      X.presheaf.map (homOfLE (k.trans h)).op x :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE k).op) x).symm

private theorem restrictSolution (h : V ≤ U) (k : W ≤ V) {x : Γ(X, V)}
    {y : Γ(Y, p ⁻¹ᵁ U)}
    (eq : p.app V x = Y.presheaf.map (homOfLE (p.preimage_mono h)).op y) :
    p.app W (X.presheaf.map (homOfLE k).op x) =
      Y.presheaf.map (homOfLE (p.preimage_mono (k.trans h))).op y := by
  rw [onRestriction, eq, restrictTwice]

private theorem affineDetection (U : X.Opens) (a b : Γ(X, U))
    (h : ∀ V : X.Opens, IsAffineOpen V → ∀ i : V ≤ U,
      X.presheaf.map (homOfLE i).op a = X.presheaf.map (homOfLE i).op b) : a = b := by
  let J := {V : X.affineOpens // (V : X.Opens) ≤ U}
  exact X.sheaf.eq_of_locally_eq' (fun j : J => j.val.val) U (fun j => homOfLE j.property)
    (Stacks.Smooth.iSup_affineOpens_le_eq X U).ge a b
    (fun j => h j.val.val j.val.property j.property)

private theorem compareOnCover {J : Type u} (D : J → X.Opens) (sub : ∀ j, D j ≤ U)
    (cover : U ≤ ⨆ j, D j) (f : Γ(X, U)) (g : Γ(Y, p ⁻¹ᵁ U))
    (h : ∀ j, p.app (D j) (X.presheaf.map (homOfLE (sub j)).op f) =
      Y.presheaf.map (homOfLE (p.preimage_mono (sub j))).op g) : p.app U f = g := by
  have cov : p ⁻¹ᵁ U ≤ ⨆ j, p ⁻¹ᵁ D j := by
    rw [← Scheme.Hom.preimage_iSup]
    exact p.preimage_mono cover
  exact Y.sheaf.eq_of_locally_eq' (fun j => p ⁻¹ᵁ D j) _ (fun j => homOfLE (p.preimage_mono
    (sub j))) cov _ _ (fun j => (onRestriction p (sub j) f).symm.trans (h j))

theorem app_injective_and_exists_of_forall_isAffineOpen
    {X Y₁ Y₂ : Scheme.{u}} (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X) (U : X.Opens)
    (h : ∀ (V : X.Opens), IsAffineOpen V → V ≤ U →
      Function.Injective (fun f : Γ(X, V) => ((i₁.app V) f, (i₂.app V) f)) ∧
        ∀ (g₁ : Γ(Y₁, i₁ ⁻¹ᵁ V)) (g₂ : Γ(Y₂, i₂ ⁻¹ᵁ V)),
          (pullback i₁ i₂).presheaf.map
              (eqToHom (show (pullback.snd i₁ i₂) ⁻¹ᵁ (i₂ ⁻¹ᵁ V) = (pullback.fst i₁ i₂) ⁻¹ᵁ (i₁ ⁻¹ᵁ
                V) by
                rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition])).op
            ((pullback.fst i₁ i₂).app (i₁ ⁻¹ᵁ V) g₁) =
            (pullback.snd i₁ i₂).app (i₂ ⁻¹ᵁ V) g₂ →
          ∃ f : Γ(X, V), (i₁.app V) f = g₁ ∧ (i₂.app V) f = g₂) :
    Function.Injective (fun f : Γ(X, U) => ((i₁.app U) f, (i₂.app U) f)) ∧
      ∀ (g₁ : Γ(Y₁, i₁ ⁻¹ᵁ U)) (g₂ : Γ(Y₂, i₂ ⁻¹ᵁ U)),
        (pullback i₁ i₂).presheaf.map
            (eqToHom (show (pullback.snd i₁ i₂) ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = (pullback.fst i₁ i₂) ⁻¹ᵁ (i₁ ⁻¹ᵁ
              U) by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition])).op
          ((pullback.fst i₁ i₂).app (i₁ ⁻¹ᵁ U) g₁) =
          (pullback.snd i₁ i₂).app (i₂ ⁻¹ᵁ U) g₂ →
        ∃ f : Γ(X, U), (i₁.app U) f = g₁ ∧ (i₂.app U) f = g₂ := by
  have detect (D : X.Opens) (inside : D ≤ U) :
      Function.Injective (fun t : Γ(X, D) => (i₁.app D t, i₂.app D t)) := by
    intro a b eq
    apply affineDetection D
    intro V aff sub
    apply (h V aff (sub.trans inside)).1
    obtain ⟨one, two⟩ := Prod.mk.inj eq
    exact Prod.ext
      ((onRestriction i₁ sub a).trans ((congrArg
        (Y₁.presheaf.map (homOfLE (i₁.preimage_mono sub)).op) one).trans
          (onRestriction i₁ sub b).symm))
      ((onRestriction i₂ sub a).trans ((congrArg
        (Y₂.presheaf.map (homOfLE (i₂.preimage_mono sub)).op) two).trans
          (onRestriction i₂ sub b).symm))
  refine ⟨detect U le_rfl, ?_⟩
  intro a b compat
  let J := Σ V : X.Opens, Σ sub : PLift (V ≤ U), {t : Γ(X, V) //
    i₁.app V t = Y₁.presheaf.map (homOfLE (i₁.preimage_mono sub.down)).op a ∧
    i₂.app V t = Y₂.presheaf.map (homOfLE (i₂.preimage_mono sub.down)).op b}
  let D : J → X.Opens := Sigma.fst
  let sub (j : J) : D j ≤ U := j.2.1.down
  let t (j : J) : Γ(X, D j) := j.2.2.val
  have cover : U ≤ ⨆ j, D j := by
    rw [← Stacks.Smooth.iSup_affineOpens_le_eq X U]
    refine iSup_le ?_
    rintro ⟨⟨V, aff⟩, inc⟩
    obtain ⟨s, e₁, e₂⟩ := (h V aff inc).2
      (Y₁.presheaf.map (homOfLE (i₁.preimage_mono inc)).op a)
      (Y₂.presheaf.map (homOfLE (i₂.preimage_mono inc)).op b) (by
        rw [onRestriction, onRestriction, ← compat]
        generalize (pullback.fst i₁ i₂).app (i₁ ⁻¹ᵁ U) a = z
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        rfl)
    exact le_iSup D ⟨V, ⟨inc⟩, s, e₁, e₂⟩
  have glue : TopCat.Presheaf.IsCompatible X.presheaf D t := by
    intro j k
    apply detect _ (inf_le_left.trans (sub j))
    exact Prod.ext
      ((restrictSolution i₁ (sub j) (inf_le_left : D j ⊓ D k ≤ D j) j.2.2.property.1).trans
        (restrictSolution i₁ (sub k) inf_le_right k.2.2.property.1).symm)
      ((restrictSolution i₂ (sub j) (inf_le_left : D j ⊓ D k ≤ D j) j.2.2.property.2).trans
        (restrictSolution i₂ (sub k) inf_le_right k.2.2.property.2).symm)
  obtain ⟨f, hf, _⟩ := X.sheaf.existsUnique_gluing' D U (fun j => homOfLE (sub j)) cover t glue
  have res (j : J) : X.presheaf.map (homOfLE (sub j)).op f = t j := hf j
  refine ⟨f, compareOnCover i₁ D sub cover f a ?_, compareOnCover i₂ D sub cover f b ?_⟩
  · intro j
    rw [res]
    exact j.2.2.property.1
  · intro j
    rw [res]
    exact j.2.2.property.2

end AlgebraicGeometry.Scheme.Hom
