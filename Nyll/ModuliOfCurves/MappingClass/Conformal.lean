/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Components
public import Nyll.ModuliOfCurves.MappingClass.IsotopyPaths
public import Nyll.ModuliOfCurves.MappingClass.Monodromy

/-!
# Fundamental group of the conformal moduli groupoid

The presentation uses all smooth metrics on a fixed marked surface,
acted on by positive functions and orientation preserving marked
diffeomorphisms. Arrows are paths with a change of representative,
modulo homotopy and continuous changes of that representative.

We compute the group of loops and the automorphisms of evaluation on
finite local systems, compatibly with monodromy. This is the topological
computation. It does not use algebraization of finite covers.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open CategoryTheory LocalClassFieldTheory Orbifold
open scoped Manifold ContDiff PreGaloisCategory FintypeCatDiscrete

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]
  {ι : Type v} (m : ι ↪ X)

/-- Fundamental groupoid of conformal structures modulo marked diffeomorphisms,
presented using metrics. -/
abbrev ConformalPaths := IsotopyPaths (Metrics X) (variations m)

/-- Map a path to the isotopy class of its change of marking. -/
def pathClass : ConformalPaths m ⥤ SingleObj (SmoothPure m) :=
  componentFunctor (Metrics X) (variations m) (component m) (same_component m)

variable (q : Metrics X)

/-- Point represented by a choice of metric. -/
abbrev based : ConformalPaths m := lifted (Metrics X) (variations m) q

include q in
theorem pathClass_equivalence : (pathClass m).IsEquivalence := by
  have : ContractibleSpace (Metrics X) := metrics_contractible X q
  exact componentFunctor_equivalence (Metrics X) (variations m) (component m)
    (same_component m) (continuous_variation m) (component_surjective m) (exists_variation m)

/-- The ordinary fundamental group is the pure mapping class group. -/
def conformalFundamentalGroup : Aut (based m q) ≃* SmoothPure m := by
  have := pathClass_equivalence m q
  exact loops (pathClass m) (based m q)

/-- The group on finite local systems is the full profinite completion. -/
def conformalProfinite :
    Aut (fiber.{u} (based m q)) ≃ₜ* TopologicalProfiniteCompletion (SmoothPure m) := by
  have := pathClass_equivalence m q
  exact profiniteGroup (pathClass m) (based m q)

theorem conformalProfinite_monodromy (a : Aut (based m q)) :
    conformalProfinite m q (monodromy.{u} (based m q) a) =
      topologicalProfiniteCompletionMap (SmoothPure m) (conformalFundamentalGroup m q a) := by
  have := pathClass_equivalence m q
  exact profiniteGroup_monodromy (pathClass m) (based m q) a

theorem conformalMonodromy_dense :
    DenseRange (monodromy.{u} (based m q)) := by
  have := pathClass_equivalence m q
  exact monodromy_dense (pathClass m) (based m q)

end Nyll.ModuliOfCurves.MappingClass
