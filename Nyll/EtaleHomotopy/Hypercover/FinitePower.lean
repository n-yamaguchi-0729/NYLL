/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.WidePullback

/-!
# Products over a finite family of base maps

Taking a finite family of arrows `X ⟶ Y` and an étale cover of `Y`, we
form the product over `X` of all the pullbacks. The family may be empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Power

variable {X Y U T : Scheme.{u}} {J : Type} [Finite J] (f : J → (X ⟶ Y)) (p : U ⟶ Y)

/-- The product of the base changes along the given arrows. -/
abbrev obj : Scheme.{u} :=
  widePullback X (fun j => pullback (f j) p) (fun j => pullback.fst (f j) p)

/-- The projection to the common source of the base arrows. -/
def π : obj f p ⟶ X := WidePullback.base (fun j => pullback.fst (f j) p)

instance [Etale p] : Etale (π f p) :=
  Wide.etale_base (fun j => pullback.fst (f j) p) (fun _ => inferInstance)

instance [Etale p] [Surjective p] : Surjective (π f p) :=
  Wide.surjective_base (fun j => pullback.fst (f j) p) (fun _ => inferInstance)
    (fun _ => inferInstance)

/-- Projection to the original scheme over one base arrow. -/
def proj (j : J) : obj f p ⟶ U :=
  WidePullback.π (fun j => pullback.fst (f j) p) j ≫ pullback.snd (f j) p

@[reassoc (attr := simp)]
theorem proj_p (j : J) : proj f p j ≫ p = π f p ≫ f j := by
  rw [proj, Category.assoc, ← pullback.condition, WidePullback.π_arrow_assoc]
  rfl

/-- The simultaneous lift from a test scheme. -/
def lift (x : T ⟶ X) (u : J → (T ⟶ U)) (h : ∀ j, u j ≫ p = x ≫ f j) :
    T ⟶ obj f p := WidePullback.lift x
  (fun j => pullback.lift x (u j) (h j).symm) (fun _ => pullback.lift_fst _ _ _)

@[reassoc (attr := simp)]
theorem lift_π (x : T ⟶ X) (u : J → (T ⟶ U)) (h : ∀ j, u j ≫ p = x ≫ f j) :
    lift f p x u h ≫ π f p = x := WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem lift_proj (x : T ⟶ X) (u : J → (T ⟶ U)) (h : ∀ j, u j ≫ p = x ≫ f j)
    (j : J) : lift f p x u h ≫ proj f p j = u j := by
  rw [lift, proj, WidePullback.lift_π_assoc, pullback.lift_snd]

/-- The structure map and the projections detect equality of maps to a product. -/
theorem hom_ext {a b : T ⟶ obj f p} (h : a ≫ π f p = b ≫ π f p)
    (h' : ∀ j, a ≫ proj f p j = b ≫ proj f p j) : a = b := by
  refine WidePullback.hom_ext (fun j => pullback.fst (f j) p) _ _ (fun j => ?_) h
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, WidePullback.π_arrow]
    exact h
  · rw [Category.assoc, Category.assoc]
    exact h' j

end Power

end EtaleHomotopy
