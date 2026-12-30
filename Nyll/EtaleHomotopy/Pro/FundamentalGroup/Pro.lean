/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Map
public import Nyll.EtaleHomotopy.Pro.StageColimit
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The fundamental pro-group

We use pointed simplicial sets under the standard vertex. The fundamental
pro-group is computed levelwise. Its homomorphisms into a fixed group are
a filtered colimit, as used in Friedlander, *Étale Homotopy of Simplicial
Schemes*, Definition 5.1 and Proposition 5.6.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy

variable {X Y : Under (SSet.stdSimplex.{u}.obj ⦋0⦌)}

/-- The distinguished vertex of a pointed simplicial set. -/
def baseVertex (X : Under (SSet.stdSimplex.{u}.obj ⦋0⦌)) : X.right _⦋0⦌ :=
  SSet.yonedaEquiv X.hom

/-- The underlying simplicial map preserves the base vertex. -/
theorem map_baseVertex (f : X ⟶ Y) : f.right.app _ (baseVertex X) = baseVertex Y :=
  (SSet.yonedaEquiv_comp X.hom f.right).symm.trans (congrArg SSet.yonedaEquiv (Under.w f))

/-- The fundamental group as a functor on pointed simplicial sets. -/
def simplicialπ₁ : Under (SSet.stdSimplex.{u}.obj ⦋0⦌) ⥤ GrpCat.{u} where
  obj X := GrpCat.of (fundamentalGroup (baseVertex X))
  map f := GrpCat.ofHom (mapFundamentalGroup f.right (map_baseVertex f))
  map_id X := GrpCat.hom_ext (mapFundamentalGroup_id (baseVertex X) (map_baseVertex (𝟙 X)))
  map_comp f g := GrpCat.hom_ext
    (mapFundamentalGroup_comp f.right g.right (map_baseVertex f)
      (map_baseVertex g) (map_baseVertex (f ≫ g)))

namespace ProSSet

/-- The fundamental pro-group of a pro-object in pointed simplicial sets. -/
def π₁ : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)) ⥤ Pro.{w, t} GrpCat.{u} :=
  Pro.map simplicialπ₁

variable (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))

/-- Taking the fundamental group commutes with evaluation at a given stage. -/
theorem π₁_obj_obj (i : P.I) :
    (π₁.obj P).diagram.obj i =
      GrpCat.of (fundamentalGroup (baseVertex (P.diagram.obj i))) := rfl

/-- Homomorphisms to a constant group are exactly the filtered colimit
of the stage homomorphisms. -/
noncomputable def π₁HomEquiv (G : GrpCat.{u}) :
    (π₁.obj P ⟶ (Pro.const _).obj G) ≃
      Limits.colimit ((π₁.obj P).stageFamily.obj G) :=
  (Pro.toConstEquiv _ _).trans
    (Iso.toEquiv (((π₁.obj P).stageColimitIso.app G).symm))

end ProSSet

end EtaleHomotopy
