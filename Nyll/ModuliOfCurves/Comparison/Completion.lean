/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.FiniteTypeTests
public import Nyll.ModuliOfCurves.Comparison.Markings

/-!
# Computing the geometric group from marked finite type charts

Separate three comparison questions. They concern descent to the chosen
tests, algebraization of local systems on one affine scheme, and paths
between marked points. The resulting isomorphism is compatible with
the canonical continuation action on the fiber of a cover.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u v w

namespace FiniteTypeTests

variable {D : Type w} [Category.{v} D]
  {k : Type u} [NormedField k]
  (q : D ⥤ Over (Spec (.of k))) (d : Tests q) (x : (diagram q).obj d)
  {G : Type u} [Group G] (ρ : Grothendieck (diagram q) ⥤ SingleObj G)

include x in
/-- All objects can be marked and any two markings are related by a unique
path class. Existence of a base point provides the first marked object. -/
theorem presentation
    (hc : ∀ a : SingleObj G, ∀ i j : FreeGroupoid (StructuredArrow a ρ), Nonempty (i ⟶ j))
    (hu : ∀ a : SingleObj G, Quiver.IsThin (FreeGroupoid (StructuredArrow a ρ))) :
    (FreeGroupoid.lift ρ).IsEquivalence :=
  Markings.presentation ρ (fun a =>
    ⟨StructuredArrow.mk (show a ⟶ ρ.obj ⟨d, x⟩ from (1 : G))⟩) hc hu

variable [ProperSpace k] [IsAlgClosed k]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [(Cover.restrict (base q) (good q).ι).IsEquivalence]
  [∀ a, ((betti q).realize a).IsEquivalence]

local notation "L" => toPaths (diagram q)
local notation "z" => chartPoint (scheme q) d x

/-- With descent and Riemann existence on the charts, a presentation of
the path groupoid computes the geometric fiber group. -/
def completion [(FreeGroupoid.lift ρ).IsEquivalence] :
    Aut (Cover.fiber (base q) d.obj (z).val) ≃ₜ* TopologicalProfiniteCompletion G :=
  (Cover.mapEquiv (base q) (good q).ι d (z).val).symm.trans
    ((betti q).completion L d x (FreeGroupoid.lift ρ))

theorem completion_monodromy [(FreeGroupoid.lift ρ).IsEquivalence]
    (a : Aut ((L).obj ⟨d, x⟩)) :
    completion q d x ρ (monodromy q d x a) =
      topologicalProfiniteCompletionMap G (Orbifold.loops (FreeGroupoid.lift ρ) _ a) := by
  let e := Cover.mapEquiv (base q) (good q).ι d (z).val
  change (betti q).completion L d x (FreeGroupoid.lift ρ)
    (e.symm (e ((betti q).loopMap L d x a))) = _
  exact (congrArg ((betti q).completion L d x (FreeGroupoid.lift ρ))
    (e.symm_apply_apply ((betti q).loopMap L d x a))).trans
    ((betti q).completion_loopMap L d x (FreeGroupoid.lift ρ) a)

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
