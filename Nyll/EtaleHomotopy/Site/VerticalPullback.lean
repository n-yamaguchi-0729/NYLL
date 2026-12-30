/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Category

/-!
# Pullbacks with a vertical arrow

Pulling back an étale map within a level along an arbitrary morphism of
étale opens gives a vertical étale map at the source. In particular the
inclusion of a single level preserves all pullbacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits

variable {X : J ⥤ Scheme.{u}} {n m : J}

/-- In a square whose two parallel vertical arrows are within their
respective levels, a pullback of the underlying schemes is a pullback
of étale opens of the diagram. -/
theorem isPullback_of_vertical {A B : (X.obj n).Etale} {C D : (X.obj m).Etale}
    (s : A ⟶ B) (t : C ⟶ D)
    {f : (levelInclusion X n).obj A ⟶ (levelInclusion X m).obj C}
    {g : (levelInclusion X n).obj B ⟶ (levelInclusion X m).obj D}
    (w : (levelInclusion X n).map s ≫ g = f ≫ (levelInclusion X m).map t)
    (h : IsPullback s.left f.left g.left t.left) :
    IsPullback ((levelInclusion X n).map s) f g ((levelInclusion X m).map t) := by
  have hbase : g.base = f.base := by
    have hb := congrArg EtaleOpen.Hom.base w
    change 𝟙 n ≫ g.base = f.base ≫ 𝟙 m at hb
    rwa [Category.id_comp, Category.comp_id] at hb
  apply IsPullback.mk' w
  · intro T a b ha hb
    apply EtaleOpen.hom_ext
    · have he := congrArg EtaleOpen.Hom.base ha
      change a.base ≫ 𝟙 n = b.base ≫ 𝟙 n at he
      rwa [Category.comp_id, Category.comp_id] at he
    exact h.hom_ext (congrArg EtaleOpen.Hom.left ha) (congrArg EtaleOpen.Hom.left hb)
  intro T a b hab
  have hleft : a.left ≫ g.left = b.left ≫ t.left := congrArg EtaleOpen.Hom.left hab
  have hs : s.left ≫ B.hom = A.hom := s.w.trans (Category.comp_id _)
  let l : T ⟶ (levelInclusion X n).obj A := ⟨a.base, h.lift a.left b.left hleft, by
    change _ ≫ A.hom = _
    rw [← hs, ← Category.assoc, h.lift_fst]
    exact a.w⟩
  refine ⟨l, EtaleOpen.hom_ext (Category.comp_id _) (h.lift_fst _ _ _),
    EtaleOpen.hom_ext ?_ (h.lift_snd _ _ _)⟩
  have he := congrArg EtaleOpen.Hom.base hab
  change a.base ≫ g.base = b.base ≫ 𝟙 m at he
  rw [hbase, Category.comp_id] at he
  exact he

/-- A pullback within a level remains a pullback when morphisms are allowed
to change level. -/
theorem isPullback_levelInclusion {A B C D : (X.obj n).Etale}
    {s : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D} {t : C ⟶ D} (h : IsPullback s f g t) :
    IsPullback ((levelInclusion X n).map s) ((levelInclusion X n).map f)
      ((levelInclusion X n).map g) ((levelInclusion X n).map t) := by
  apply isPullback_of_vertical s t
  · rw [← Functor.map_comp, ← Functor.map_comp, h.w]
  exact h.map (Scheme.Etale.forget _ ⋙ Over.forget _)

instance {A B C : (X.obj n).Etale} (f : A ⟶ C) (g : B ⟶ C) :
    PreservesLimit (cospan f g) (levelInclusion X n) :=
  preservesLimit_of_preserves_limit_cone (pullbackIsPullback f g)
    ((isLimitMapConePullbackConeEquiv _ _).symm
      (isPullback_levelInclusion (X := X) (IsPullback.of_hasPullback f g)).isLimit)

instance {A : (X.obj n).Etale} (R : Presieve A) :
    (levelInclusion X n).PreservesPairwisePullbacks R where

end EtaleHomotopy
