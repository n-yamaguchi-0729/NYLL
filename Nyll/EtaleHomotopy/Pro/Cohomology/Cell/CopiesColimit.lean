/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Copies
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Colimit
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Singular simplices of a disjoint union

The projection of a singular simplex to a discrete space is constant,
so the singular simplicial set functor preserves coproducts of copies.
Exactness of coproducts in abelian groups therefore gives the integral
comparison theorem for such coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Convexity SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Cell

variable (I : Type u) (X : TopCat.{u})

/-- A singular simplex of the disjoint union is a choice of a copy and a
simplex in that copy. -/
def singularCopiesEquiv (n : ℕ) :
    (Σ _ : I, TopCat.toSSet.obj X _⦋n⦌) ≃ TopCat.toSSet.obj (copies I X) _⦋n⦌ where
  toFun z := (TopCat.toSSet.map (copyIn I X z.1)).app _ z.2
  invFun z :=
    let f := TopCat.toSSetObjEquiv _ _ z
    ⟨(f (StdSimplex.single 0)).1, (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.snd.comp f)⟩
  left_inv _ := rfl
  right_inv z := by
    let f := TopCat.toSSetObjEquiv _ _ z
    apply (TopCat.toSSetObjEquiv _ _).injective
    refine ContinuousMap.ext fun t ↦ Prod.ext ?_ rfl
    exact isPreconnected_univ.constant (continuous_fst.comp f.continuous).continuousOn
      (Set.mem_univ (StdSimplex.single 0)) (Set.mem_univ t)

/-- Singular simplicial sets preserve the concrete coproduct of copies. -/
def singularCopiesIsColimit :
    IsColimit (Cofan.mk (TopCat.toSSet.obj (copies I X))
      (fun i : I ↦ TopCat.toSSet.map (copyIn I X i))) :=
  evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦
    (isColimitMapCoconeCofanMkEquiv _ _ _).invFun
      (((Cofan.nonempty_isColimit_iff_bijective_fromSigma
        (Cofan.mk _ (fun i : I ↦ (TopCat.toSSet.map (copyIn I X i)).app (op ⦋n⦌)))).mpr
          (singularCopiesEquiv I X n).bijective).some)

/-- Singular simplices of the realized simplicial coproduct form a coproduct. -/
def realizedSingularIsColimit (A : SSet.{u}) :
    IsColimit ((SSet.toTop ⋙ TopCat.toSSet).mapCocone
      (Cofan.mk (sum I A) (sumIn I A))) := by
  apply (isColimitMapCoconeCofanMkEquiv _ _ _).invFun
  refine (singularCopiesIsColimit I |A|).ofIsoColimit
    (Cofan.ext (TopCat.toSSet.mapIso (realizedIso I A)).symm ?_)
  intro i
  change TopCat.toSSet.map (copyIn I |A| i) ≫ TopCat.toSSet.map (realizedIso I A).inv =
    TopCat.toSSet.map (SSet.toTop.map (sumIn I A i))
  rw [← TopCat.toSSet.map_comp, ← sumIn_realizedIso, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Cell

/-- The integral comparison is preserved by an arbitrary disjoint union
of copies of a simplicial set. -/
theorem IntegralComparison.copies {A : SSet.{u}} (hA : IntegralComparison A) (I : Type u) :
    IntegralComparison (Cell.sum I A) :=
  of_colimit (coproductIsCoproduct (fun _ : I ↦ A)) (Cell.realizedSingularIsColimit I A)
    (fun _ ↦ hA)

end EtaleHomotopy
