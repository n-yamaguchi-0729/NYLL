/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.OrdinaryPullback
public import Nyll.EtaleHomotopy.Site.WholeBaseChange

/-!
# The sheaf map along a simplex operator

The projection of a pulled back étale open to the original open
gives the direct image form of the transition of a simplicial sheaf.
Its adjoint is a morphism from the ordinary pullback, and determines
the induced map on cohomology of the levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

variable (X : SimplicialObject Scheme.{u}) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)

/-- The projection of an étale open after base change along a simplex operator. -/
def levelProjection : pullbackEtale (X.map a) ⋙ levelInclusion X m ⟶ levelInclusion X n where
  app U := ⟨a, pullback.fst U.hom (X.map a), pullback.condition⟩
  naturality {_ _} g := hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (pullbackEtale_isPullback (X.map a) g).w

/-- The adjoint transition, with target the ordinary direct image. -/
def levelDirectTransition : restrictSheaf X n Ab.{u + 1} ⟶
    restrictSheaf X m Ab.{u + 1} ⋙ ordinaryPushforward Ab.{u + 1} (X.map a) where
  app F := ⟨Functor.whiskerRight (NatTrans.op (levelProjection X a)) F.obj⟩
  naturality {_ _} g := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (g.hom.naturality ((levelProjection X a).app U.unop).op).symm

/-- The pullback transition of an abelian sheaf on a simplicial scheme. -/
def levelTransition :
    restrictSheaf X n Ab.{u + 1} ⋙ ordinaryPullback (X.map a) ⟶ restrictSheaf X m Ab.{u + 1} where
  app F := ((ordinaryAdjunction (X.map a)).homEquiv _ _).symm ((levelDirectTransition X a).app F)
  naturality {_ _} g := by
    apply ((ordinaryAdjunction (X.map a)).homEquiv _ _).injective
    rw [Functor.comp_map, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (levelDirectTransition X a).naturality g

theorem levelTransition_homEquiv (F : AbelianSheaf X) :
    (ordinaryAdjunction (X.map a)).homEquiv _ _ ((levelTransition X a).app F) =
      (levelDirectTransition X a).app F := Equiv.apply_symm_apply _ _

/-- Evaluation on whole levels recovers the action of the simplex operator. -/
theorem levelDirectTransition_whole (F : AbelianSheaf X) :
    (levelSections (X.obj n)).map ((levelDirectTransition X a).app F) =
      F.obj.map ((whole X).map a).op ≫
        (ordinarySectionsPushforward (X.map a)).hom.app
          ((restrictSheaf X m Ab.{u + 1}).obj F) := by
  let U := Scheme.Etale.mk (𝟙 (X.obj n))
  change F.obj.map ((levelProjection X a).app U).op =
    _ ≫ F.obj.map ((levelInclusion X m).map (ordinaryPullbackWhole (X.map a)).hom).op
  erw [← F.obj.map_comp, ← op_comp]
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  exact whole_ext (Category.id_comp _).symm

/-- Cohomology along a simplex operator, using ordinary pullback followed by
the transition of the coefficients. -/
def levelCohomologyTransition (F : AbelianSheaf X) (q : ℕ) :
    (levelCohomology (X.obj n) q).obj ((restrictSheaf X n Ab.{u + 1}).obj F) ⟶
      (levelCohomology (X.obj m) q).obj ((restrictSheaf X m Ab.{u + 1}).obj F) :=
  (ordinaryCohomologyPullback (X.map a) q).app ((restrictSheaf X n Ab.{u + 1}).obj F) ≫
    (levelCohomology (X.obj m) q).map ((levelTransition X a).app F)

end EtaleHomotopy
