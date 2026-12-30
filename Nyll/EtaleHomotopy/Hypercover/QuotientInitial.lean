/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Quotient

/-!
# Initiality after passing to homotopy classes

Friedlander, *Étale homotopy of simplicial schemes*, Lemma 3.5. If a
left adjoint induces a functor between quotient categories and the source
quotient is cofiltered, the induced functor is initial. The right adjoint
does not have to descend.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

/-- Initiality of the functor induced by a left adjoint on quotient categories. -/
theorem quotient_initial_of_adjunction {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (r : HomRel C) (s : HomRel D) [IsCofilteredOrEmpty (CategoryTheory.Quotient r)]
    (h : ∀ X Y (f g : X ⟶ Y), r f g →
      (F ⋙ CategoryTheory.Quotient.functor s).map f =
        (F ⋙ CategoryTheory.Quotient.functor s).map g) :
    (CategoryTheory.Quotient.lift r (F ⋙ CategoryTheory.Quotient.functor s) h).Initial := by
  let A := CategoryTheory.Quotient.functor r
  let B := CategoryTheory.Quotient.functor s
  let Q := CategoryTheory.Quotient.lift r (F ⋙ B) h
  apply Functor.initial_of_exists_of_isCofiltered
  · rintro ⟨Y⟩
    exact ⟨A.obj (G.obj Y), ⟨B.map (adj.counit.app Y)⟩⟩
  · rintro ⟨Y⟩ ⟨X⟩ a b
    obtain ⟨f, rfl⟩ := B.map_surjective (X := F.obj X) (Y := Y) a
    obtain ⟨g, rfl⟩ := B.map_surjective (X := F.obj X) (Y := Y) b
    have e (t : F.obj X ⟶ Y) :
        B.map t = Q.map (A.map (adj.homEquiv X Y t)) ≫ B.map (adj.counit.app Y) := by
      change B.map t = B.map (F.map (adj.homEquiv X Y t)) ≫ B.map (adj.counit.app Y)
      rw [← B.map_comp]
      exact congrArg B.map (((adj.homEquiv X Y).symm_apply_apply t).symm.trans
        (adj.homEquiv_counit X Y _))
    obtain ⟨Z, k, hk⟩ := IsCofilteredOrEmpty.cone_maps
      (A.map (adj.homEquiv X Y f)) (A.map (adj.homEquiv X Y g))
    refine ⟨Z, k, ?_⟩
    change Q.map k ≫ B.map f = Q.map k ≫ B.map g
    rw [e f, e g, ← Category.assoc, ← Category.assoc, ← Q.map_comp, ← Q.map_comp, hk]

end EtaleHomotopy
