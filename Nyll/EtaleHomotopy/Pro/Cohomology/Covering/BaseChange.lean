/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Universal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Over

/-!
# Pulling simplicial sets back to a covering

Over a fixed base, pullback followed by forgetting the projection
to the total space is a functor. Its natural map to the original
simplicial set is cartesian. Hence this functor preserves all the
colimits computed pointwise in the universe of simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe u w v

namespace EtaleHomotopy.CartesianCover

variable {A B X Y : SSet.{u}} {p : A ⟶ B}

/-- Cartesian coverings are stable under arbitrary simplicial base change. -/
theorem pullback_cover (hp : CartesianCover p) {q : X ⟶ Y} {i : X ⟶ A} {f : Y ⟶ B}
    (s : IsPullback i q p f) : CartesianCover q := by
  intro j k a
  have h (l : SimplexCategoryᵒᵖ) : IsPullback (i.app l) (q.app l) (p.app l) (f.app l) :=
    s.map ((evaluation _ _).obj l)
  refine IsPullback.of_right ?_ (q.naturality a) (h k)
  rw [i.naturality, f.naturality]
  exact (h j).paste_horiz (hp a)

/-- Pull back to the total space and forget the structure map. -/
def baseChange (p : A ⟶ B) : Over B ⥤ SSet.{u} := Over.pullback p ⋙ Over.forget A

/-- Projection of the pullback onto the original object. -/
def projection (p : A ⟶ B) : baseChange p ⟶ Over.forget B where
  app U := pullback.fst U.hom p
  naturality _ _ _ := pullback.lift_fst _ _ _

/-- The projection on a slice object is a pullback of the fixed map. -/
theorem projection_square (p : A ⟶ B) (U : Over B) :
    IsPullback ((Over.pullback p).obj U).hom ((projection p).app U) p U.hom :=
  (IsPullback.of_hasPullback _ _).flip

/-- Every naturality square of the projection is a pullback. -/
theorem projection_cartesian (p : A ⟶ B) : NatTrans.Equifibered (projection p) := by
  intro U V f
  refine IsPullback.of_right ?_ ((projection p).naturality f) (projection_square p V)
  change IsPullback (((Over.pullback p).map f).left ≫ ((Over.pullback p).obj V).hom)
    _ _ (f.left ≫ V.hom)
  rw [Over.w, Over.w]
  exact projection_square p U

/-- Each object of the slice pulls back to a cartesian covering. -/
theorem projection_cover (hp : CartesianCover p) (U : Over B) :
    CartesianCover ((projection p).app U) :=
  hp.pullback_cover (projection_square p U)

/-- Pullback in simplicial sets preserves colimits of all small diagrams. -/
theorem preserves_colimits (p : A ⟶ B) (J : Type w) [Category.{v} J]
    [HasColimitsOfShape J (Type u)] : PreservesColimitsOfShape J (baseChange p) := by
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  have h := isColimitOfPreserves (Over.forget B) hc
  refine universal_colimit h ((baseChange p).mapCocone c)
    (Functor.whiskerLeft K (projection p)) ((projection p).app c.pt)
    ?_ ((projection_cartesian p).whiskerLeft K) (fun j ↦ projection_cartesian p (c.ι.app j))
  exact NatTrans.ext (funext fun j ↦ ((projection p).naturality (c.ι.app j)).symm)

end EtaleHomotopy.CartesianCover
