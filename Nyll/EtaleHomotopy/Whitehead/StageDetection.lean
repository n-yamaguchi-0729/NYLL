/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category

/-!
# Testing a pro-isomorphism on the stages of the two objects

To construct an inverse it suffices to lift the structure maps to
the source stages uniquely, and to detect equality after pullback
into each target stage. This permits tests restricted to truncated
targets in the pro-Whitehead theorem.
-/

@[expose] public section

open CategoryTheory

universe w t u v

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {X Y : Pro.{w, t} C}

/-- It suffices to test pullback on the stages of the domain and codomain. -/
theorem isIso_of_pull_stages (f : X ⟶ Y)
    (hx : ∀ i : X.I, Function.Bijective
      (f.pull : Y.To (X.diagram.obj i) → X.To (X.diagram.obj i)))
    (hy : ∀ j : Y.I, Function.Injective
      (f.pull : Y.To (Y.diagram.obj j) → X.To (Y.diagram.obj j))) : IsIso f := by
  choose l hl using fun i ↦ (hx i).surjective ((𝟙 X : X ⟶ X).app i)
  let g : Y ⟶ X :=
    { app := l
      naturality := fun {i k} a ↦ (hx k).injective (by
        rw [Hom.pull_post, hl i, hl k]
        exact (𝟙 X : X ⟶ X).naturality a) }
  have e : f ≫ g = 𝟙 X := hom_ext hl
  refine ⟨g, e, hom_ext fun j ↦ hy j ?_⟩
  change (f ≫ g ≫ f).app j = (f ≫ 𝟙 Y).app j
  rw [← Category.assoc, e, Category.id_comp, Category.comp_id]

end EtaleHomotopy.Pro
