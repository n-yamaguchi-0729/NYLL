/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.VerticalPullback

/-!
# Base change of étale opens within a level

A morphism of étale opens can have a non-étale underlying map. Its
pullback of a vertical arrow is nevertheless again vertical and étale,
since it is an ordinary base change of an étale morphism of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits

namespace EtaleOpen

noncomputable section

variable {X : J ⥤ Scheme.{u}} {m : J}
  {U : EtaleOpen X} {A B : (X.obj m).Etale}
  (f : U ⟶ (levelInclusion X m).obj B) (g : A ⟶ B)

/-- The pullback, as an ordinary étale open at the source level. -/
abbrev baseChange : (X.obj U.level).Etale :=
  Scheme.Etale.mk (pullback.fst f.left g.left ≫ U.hom)

/-- The vertical projection from the pullback. -/
abbrev baseChangeFst : baseChange f g ⟶ U.obj :=
  MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤) (A := baseChange f g)
    (B := U.obj) (pullback.fst f.left g.left) rfl

/-- The projection over the prescribed index map. -/
abbrev baseChangeSnd : (levelInclusion X U.level).obj (baseChange f g) ⟶
    (levelInclusion X m).obj A :=
  ⟨f.base, pullback.snd f.left g.left, by
    have hg : g.left ≫ B.hom = A.hom := g.w.trans (Category.comp_id _)
    change pullback.snd f.left g.left ≫ A.hom =
      (pullback.fst f.left g.left ≫ U.hom) ≫ X.map f.base
    rw [← hg, ← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst f.left g.left ≫ ·) f.w⟩

/-- The base change square is a pullback in the category of étale opens. -/
theorem isPullback_baseChange :
    IsPullback ((levelInclusion X U.level).map (baseChangeFst f g)) (baseChangeSnd f g)
      f ((levelInclusion X m).map g) := by
  apply isPullback_of_vertical (baseChangeFst f g) g
  · exact hom_ext ((Category.id_comp f.base).trans (Category.comp_id f.base).symm)
      (pullback.condition (f := f.left) (g := g.left))
  exact IsPullback.of_hasPullback f.left g.left

/-- Pullback along any morphism exists for a vertical étale arrow. -/
theorem hasPullback_vertical : HasPullback f ((levelInclusion X m).map g) :=
  (isPullback_baseChange f g).hasPullback

end

end EtaleOpen

end EtaleHomotopy
