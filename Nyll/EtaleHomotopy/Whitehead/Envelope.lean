/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.HomotopyCategory

/-!
# The simplicial set cofree on a family of simplex sets

Embed any simplicial set into a simplicial set for which a map is
specified by one function in each dimension. This allows us to replace
a stage map by a monomorphism while retaining a strict projection to
its original target.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

/-- The cofree simplicial set on the underlying graded set of simplices. -/
def envelope (X : SSet.{u}) : SSet.{u} where
  obj i := ∀ j : SimplexCategoryᵒᵖ, (i ⟶ j) → X.obj j
  map a := TypeCat.ofHom fun x j b ↦ x j (a ≫ b)
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun j ↦ funext fun a ↦ ?_
    exact congrArg (x j) (Category.id_comp a)
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun j ↦ funext fun c ↦ ?_
    exact congrArg (x j) (Category.assoc a b c)

namespace Envelope

variable {A B X Y : SSet.{u}}

/-- Arbitrary functions on simplices determine a simplicial map to the envelope. -/
def lift (f : ∀ i, A.obj i → X.obj i) : A ⟶ envelope X where
  app _ := TypeCat.ofHom fun x j a ↦ f j (A.map a x)
  naturality {i j} a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun k ↦ funext fun b ↦ ?_
    change f k (A.map b (A.map a x)) = f k (A.map (a ≫ b) x)
    rw [A.map_comp]
    rfl

/-- It suffices to compare the values at the identity arrows. -/
theorem ext {f g : A ⟶ envelope X}
    (h : ∀ i x, f.app i x i (𝟙 i) = g.app i x i (𝟙 i)) : f = g := by
  refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun j ↦ funext fun a ↦ ?_
  have e := h j (A.map a x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
  change f.app i x j (a ≫ 𝟙 j) = g.app i x j (a ≫ 𝟙 j) at e
  rwa [Category.comp_id] at e

/-- The natural inclusion records all faces and degeneracies of the simplex. -/
def inclusion (X : SSet.{u}) : X ⟶ envelope X := lift fun _ x ↦ x

instance (X : SSet.{u}) : Mono (inclusion X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro i
  rw [mono_iff_injective]
  intro x y h
  have e := congrArg (fun z : (envelope X).obj i ↦ z i (𝟙 i)) h
  change X.map (𝟙 i) x = X.map (𝟙 i) y at e
  rwa [X.map_id] at e

/-- The map on envelopes induced by a simplicial map. -/
def map (a : X ⟶ Y) : envelope X ⟶ envelope Y where
  app _ := TypeCat.ofHom fun z j b ↦ a.app j (z j b)
  naturality _ _ _ := rfl

@[reassoc]
theorem inclusion_map (a : X ⟶ Y) : inclusion X ≫ map a = a ≫ inclusion Y := by
  apply ext
  intro i x
  change a.app i (X.map (𝟙 i) x) = Y.map (𝟙 i) (a.app i x)
  rw [X.map_id, Y.map_id]
  rfl

end Envelope

end EtaleHomotopy.Whitehead
