/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Equivalence
public import Nyll.ModuliOfCurves.Comparison.Paths
public import Nyll.ModuliOfCurves.MappingClass.Monodromy

/-!
# Loop transport on an algebraic diagram

Ordinary loops act on the algebraic fiber without any comparison theorem.
When individual charts satisfy comparison this same map identifies with
the canonical completion map, including its topology.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open CategoryTheory.PreGaloisCategory LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u v w s t

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω] {C : Type s} [Category.{t} C]
  (L : Grothendieck P ⥤ C) [L.IsLocalization ⊤]

/-- Automorphisms of evaluation do not change when paths are localized. -/
def evaluationGroup (z : Grothendieck P) :
    Aut (evaluate P z) ≃ₜ* Aut (Orbifold.fiber.{u} (L.obj z)) :=
  autEquivOfCompIsoOfEquivalence (restrictPaths L) (eqToIso (restrictPaths_evaluate L z))

namespace Transport

variable (T : Transport r P Ω) (d : D) (x : P.obj d)

/-- The homomorphism induced by monodromy of algebraic covers along paths
and changes of test. -/
def loopMap : Aut (L.obj ⟨d, x⟩) →* Aut (Cover.fiber r d (T.point d x)) :=
  (autHomOfCompIso T.coverFunctor (eqToIso (T.evaluation_eq d x))).toMonoidHom.comp
    ((evaluationGroup L ⟨d, x⟩).symm.toMonoidHom.comp (Orbifold.monodromy.{u} _))

variable [∀ d, (T.realize d).IsEquivalence]

/-- The comparison at the chosen base point, before identifying the path groupoid. -/
def compareFiber :
    Aut (Cover.fiber r d (T.point d x)) ≃ₜ* Aut (Orbifold.fiber.{u} (L.obj ⟨d, x⟩)) :=
  (T.fiberGroup d x).trans (evaluationGroup L ⟨d, x⟩)

theorem compareFiber_loopMap (a : Aut (L.obj ⟨d, x⟩)) :
    T.compareFiber L d x (T.loopMap L d x a) = Orbifold.monodromy.{u} _ a := by
  exact (T.compareFiber L d x).apply_symm_apply _

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] (p : C ⥤ SingleObj G) [p.IsEquivalence]

/-- Identification with the full profinite completion from a presentation
of the path groupoid by a discrete group. -/
def completion :
    Aut (Cover.fiber r d (T.point d x)) ≃ₜ* TopologicalProfiniteCompletion G :=
  (T.compareFiber L d x).trans (Orbifold.profiniteGroup p _)

theorem completion_loopMap (a : Aut (L.obj ⟨d, x⟩)) :
    T.completion L d x p (T.loopMap L d x a) =
      topologicalProfiniteCompletionMap G (Orbifold.loops p _ a) := by
  change Orbifold.profiniteGroup p _ (T.compareFiber L d x (T.loopMap L d x a)) = _
  rw [T.compareFiber_loopMap L d x a]
  exact Orbifold.profiniteGroup_monodromy p _ a

include p in
theorem loopMap_dense : DenseRange (T.loopMap L d x) := by
  have h := (T.compareFiber L d x).symm.surjective.denseRange.comp
    (Orbifold.monodromy_dense p (L.obj ⟨d, x⟩)) (T.compareFiber L d x).symm.continuous
  exact h

end Transport

end Nyll.ModuliOfCurves.Comparison
