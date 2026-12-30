/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Stack.Transport.UliftStack
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyUniqueness

/-!
# Changing the universe of the target of a fibred functor

The explicit stackification uses large hom sets. To apply Tag 04W9 to
a target such as FÉt, lift the target and descend the equivalence of
morphism categories along the change of universe.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory

universe u v w v₁ w₁ v₂ w₂ v₃ w₃

variable {C : Type u} [Category.{v} C]
  {D : Type w₁} [Category.{v₁} D] {E : Type w₂} [Category.{v₂} E]
  {T : Type w₃} [Category.{v₃} T] (p : D ⥤ C) {q : E ⥤ C} {r : T ⥤ C}
  {y : E ⥤ T}

/-- Postcompose a family of fibred functors, including the transformations over identities. -/
def post (h : q.IsFibredOneMorphism r y) : p.FibredMor q ⥤ p.FibredMor r where
  obj F := ⟨F.functor ⋙ y, F.isFibredOneMorphism.comp h⟩
  map a :=
    { trans := Functor.whiskerRight a.trans y
      isHomLift := fun d => by
        have := a.isHomLift d
        exact h.map_isHomLift _ _ }
  map_id F := Functor.FibredMor.Hom.ext' (NatTrans.ext (funext fun d =>
    y.map_id (F.functor.obj d)))
  map_comp a b := Functor.FibredMor.Hom.ext' (NatTrans.ext (funext fun d =>
    y.map_comp (a.trans.app d) (b.trans.app d)))

variable (A : BasedCategory.{v₂, w₂} C)

/-- The equivalence of morphism categories with the universe lift of the target. -/
def liftTarget : p.FibredMor A.p ≌
    p.FibredMor (BasedCategory.ulift.{v, u, v₂, w₂, w, 0} A).p := by
  let e := BasedCategory.uliftEquivalence.{v, u, v₂, w₂, w, 0} A
  have hu : A.p.IsFibredOneMorphism _ e.functor.toFunctor :=
    ⟨e.functor.w, by
      intro _ _ f _ _ a ha
      exact e.isStronglyCartesian_map f a⟩
  have hd : (BasedCategory.ulift.{v, u, v₂, w₂, w, 0} A).p.IsFibredOneMorphism A.p
      e.inverse.toFunctor :=
    ⟨e.inverse.w, by
      intro _ _ f _ _ a ha
      exact e.symm.isStronglyCartesian_map f a⟩
  exact
    { functor := post p hu
      inverse := post p hd
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun X =>
        (congrArg (· ≫ 𝟙 _) ((post p hu).map_id X)).trans (Category.id_comp _) }

end Nyll.ModuliOfCurves.Cover
