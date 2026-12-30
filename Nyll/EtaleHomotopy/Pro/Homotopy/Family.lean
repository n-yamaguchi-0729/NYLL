/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Homotopies given by families over the interval

A family indexed in degree `n` by maps from `[n]` to `[1]` and compatible
with restriction defines a simplicial homotopy after application of
any set-valued functor.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy

variable {C : Type s} [Category.{v} C] {X Y : SimplicialObject C}
  {f g : X ⟶ Y} (F : C ⥤ Type u)
  (h : ∀ n : ℕ, (⦋n⦌ ⟶ ⦋1⦌) → (X _⦋n⦌ ⟶ Y _⦋n⦌))
  (hn : ∀ {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋1⦌),
    X.map b.op ≫ h m (b ≫ a) = h n a ≫ Y.map b.op)

/-- The map from the cylinder associated to an interval-indexed family. -/
noncomputable def cylinderMapOfFamily :
    ((SimplicialObject.whiskering C _).obj F).obj X ⊗ Δ[1] ⟶
      ((SimplicialObject.whiskering C _).obj F).obj Y where
  app n := TypeCat.ofHom fun x ↦
    F.map (h n.unop.len (SSet.stdSimplex.objEquiv x.2)) x.1
  naturality {n m} b := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have e := congrArg F.map (hn b.unop (SSet.stdSimplex.objEquiv x.2))
    rw [F.map_comp, F.map_comp] at e
    exact ConcreteCategory.congr_hom e x.1

/-- An interval-indexed natural family with the stated endpoints gives
a homotopy between the images under `F`. -/
noncomputable def simplicialHomotopyOfFamily
    (hz : ∀ n, h n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) = f.app (op ⦋n⦌))
    (ho : ∀ n, h n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = g.app (op ⦋n⦌)) :
    SSet.Homotopy (((SimplicialObject.whiskering C _).obj F).map f)
      (((SimplicialObject.whiskering C _).obj F).map g) where
  h := cylinderMapOfFamily F h hn
  h₀ := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom (congrArg F.map (hz n.unop.len)) x
  h₁ := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom (congrArg F.map (ho n.unop.len)) x
  rel := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

end EtaleHomotopy
