/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Transport
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The cosimplicial object of cochains with local coefficients

A cochain assigns a value in the appropriate fiber to each simplex.
The structure maps use restriction of simplices and transport of
coefficients.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] {l m n : SimplexCategory} (L : LocalSystem X A)

/-- Cochains in simplicial degree `n`. -/
noncomputable def sections (n : SimplexCategory) : A :=
  ∏ᶜ fun x : X.obj (op n) ↦ L.fiber x

/-- Evaluation at a specified simplex. -/
noncomputable def eval (x : X.obj (op n)) : L.sections n ⟶ L.fiber x :=
  Pi.π _ x

/-- Two maps into cochains are equal if they have the same evaluations. -/
theorem sections_ext {P : A} {f g : P ⟶ L.sections n}
    (h : ∀ x : X.obj (op n), f ≫ L.eval x = g ≫ L.eval x) : f = g :=
  Pi.hom_ext _ _ h

/-- The map of cochains given by a simplicial operator. -/
noncomputable def sectionsMap (a : m ⟶ n) : L.sections m ⟶ L.sections n :=
  Pi.lift (fun y : X.obj (op n) ↦ L.eval (X.map a.op y) ≫ L.transport a rfl)

/-- Evaluating a transformed cochain amounts to evaluation on a
restriction followed by the transport of coefficients. -/
@[reassoc]
theorem sectionsMap_eval (a : m ⟶ n) {x : X.obj (op m)} {y : X.obj (op n)}
    (h : X.map a.op y = x) :
    L.sectionsMap a ≫ L.eval y = L.eval x ≫ L.transport a h := by
  subst x
  exact Pi.lift_comp_π _ _

/-- Identity operators do not change a cochain. -/
@[simp]
theorem sectionsMap_id (n : SimplexCategory) : L.sectionsMap (𝟙 n) = 𝟙 _ := by
  refine L.sections_ext fun x ↦ ?_
  have h : X.map (𝟙 n).op x = x := by rw [op_id, X.map_id]; rfl
  rw [L.sectionsMap_eval _ h, L.transport_id, Category.comp_id, Category.id_comp]

/-- The cosimplicial action respects composition. -/
theorem sectionsMap_comp (a : l ⟶ m) (b : m ⟶ n) :
    L.sectionsMap (a ≫ b) = L.sectionsMap a ≫ L.sectionsMap b := by
  refine L.sections_ext fun z ↦ ?_
  have h : X.map (a ≫ b).op z = X.map a.op (X.map b.op z) := by
    rw [op_comp, X.map_comp]
    rfl
  rw [L.sectionsMap_eval _ h, L.transport_comp a b rfl rfl h, Category.assoc,
    L.sectionsMap_eval b (y := z) rfl, L.sectionsMap_eval_assoc a (y := X.map b.op z) rfl]

/-- The cosimplicial object of cochains of a local coefficient system. -/
noncomputable def cosimplicial : CosimplicialObject A where
  obj := L.sections
  map a := L.sectionsMap a
  map_id := L.sectionsMap_id
  map_comp := L.sectionsMap_comp

end EtaleHomotopy.LocalSystem
