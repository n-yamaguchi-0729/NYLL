/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Adjoint
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular evaluation associated to the triangulated prism

Evaluating a singular simplex of the path space along the graph of a
simplex of the interval gives a simplicial map. For a simplicial
cylinder in a singular complex, this reverses the construction of
the family of topological paths by triangulation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Prism

variable {X : SSet.{u}} {Y : TopCat.{u}} {n m : ℕ}

/-- Graph of a simplex of the interval, as a prism chart. -/
def graph (a : (Δ[1] : SSet.{u}) _⦋n⦌) : Fin (n + 1) →o Fin (n + 1) × Fin 2 where
  toFun i := (i, SSet.stdSimplex.objEquiv a i)
  monotone' _ _ h := ⟨h, (SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv a)).monotone h⟩

/-- The graph chart projects to the original barycentric coordinate. -/
theorem chart_graph_fst (a : (Δ[1] : SSet.{u}) _⦋n⦌) (s : StdSimplex ℝ (Fin (n + 1))) :
    (chart (graph a) s).1 = s := by
  change (s.map (graph a)).map Prod.fst = s
  rw [StdSimplex.map_map]
  exact s.map_id

/-- The time coordinate of the graph respects simplicial operators. -/
theorem chart_graph_snd (a : (Δ[1] : SSet.{u}) _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (s : StdSimplex ℝ (Fin (m + 1))) :
    (chart (graph (Δ[1].map f.op a)) s).2 =
      (chart (graph a) (s.map (SimplexCategory.Hom.toOrderHom f))).2 := by
  apply Subtype.ext
  change ((s.map (graph _)).map Prod.snd).weights 1 =
    (((s.map _).map (graph a)).map Prod.snd).weights 1
  rw [StdSimplex.map_map, StdSimplex.map_map, StdSimplex.map_map]
  rfl

/-- The graph of the time coordinate recovers each simplex of the cylinder. -/
theorem cylinderSimplex_graph (x : X _⦋n⦌) (a : (Δ[1] : SSet.{u}) _⦋n⦌) :
    cylinderSimplex x (graph a) = (x, a) := by
  apply Prod.ext
  · change X.map (𝟙 (op ⦋n⦌)) x = x
    rw [X.map_id]
    rfl
  · change SSet.stdSimplex.objEquiv.symm (height (graph a)) = a
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext i
    rfl

/-- Evaluate a family of paths at the time prescribed by a simplex of the interval. -/
def singularEvaluation (Y : TopCat.{u}) :
    TopCat.toSSet.obj (TopCat.of C(unitInterval, Y)) ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y where
  app n := TypeCat.ofHom fun z ↦ (Y.toSSetObjEquiv n).symm
    ⟨fun s ↦ (TopCat.of C(unitInterval, Y)).toSSetObjEquiv n z.1 s (chart (graph z.2) s).2,
      Continuous.eval (ContinuousMap.continuous _) (continuous_chart _).snd⟩
  naturality {n m} f := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply (Y.toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun s ↦ ?_
    exact congrArg ((TopCat.of C(unitInterval, Y)).toSSetObjEquiv n z.1
      (s.map (SimplexCategory.Hom.toOrderHom f.unop))) (chart_graph_snd z.2 f.unop s)

/-- At the lower endpoint the map evaluates at time zero. -/
theorem singularEvaluation_zero (Y : TopCat.{u}) :
    SSet.ι₀ ≫ singularEvaluation Y = TopCat.toSSet.map (evaluate Y 0) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply (Y.toSSetObjEquiv n).injective
  refine ContinuousMap.ext fun s ↦ ?_
  exact congrArg ((TopCat.of C(unitInterval, Y)).toSSetObjEquiv n x s)
    (congrArg Prod.snd (chart_layer_zero s))

/-- At the upper endpoint the map evaluates at time one. -/
theorem singularEvaluation_one (Y : TopCat.{u}) :
    SSet.ι₁ ≫ singularEvaluation Y = TopCat.toSSet.map (evaluate Y 1) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply (Y.toSSetObjEquiv n).injective
  refine ContinuousMap.ext fun s ↦ ?_
  exact congrArg ((TopCat.of C(unitInterval, Y)).toSSetObjEquiv n x s)
    (congrArg Prod.snd (chart_layer_one s))

/-- The prism family evaluates to the original simplicial cylinder. -/
theorem paths_evaluation (K : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y) :
    paths K ▷ Δ[1] ≫ singularEvaluation Y = K := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  apply (Y.toSSetObjEquiv n).injective
  refine ContinuousMap.ext fun s ↦ ?_
  have h := realize_chart K z.1 (graph z.2) s
  rw [cylinderSimplex_graph] at h
  change realize K z.1 (s, (chart (graph z.2) s).2) = _
  have e : (s, (chart (graph z.2) s).2) = chart (graph z.2) s :=
    Prod.ext (chart_graph_fst z.2 s).symm rfl
  exact (congrArg (realize K z.1) e).trans h

end EtaleHomotopy.Prism
