/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.RationalFiber
public import Nyll.ModuliOfCurves.Comparison.Evaluation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorComparison
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Local constancy of the number of points above a point

Restrict to an open connected component of the scheme. Comparison of
geometric fiber functors there shows that the cardinal does not change
on the corresponding open subset of the space of rational points.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Filter Set
open scoped Topology

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {r : X ⟶ Spec (.of k)}
  {s : Y ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}

namespace Point

variable [IsAlgClosed k] (A : FiniteEtale X)

theorem finite_fiber (x : Point r) : (project r A ⁻¹' {x}).Finite :=
  Finite.of_equiv _ (geometricFiber A x).symm

/-- Two geometric fibers over the same connected open are isomorphic. -/
theorem fiber_iso {U : X.Opens} [ConnectedSpace U] {x y : Point r}
    (hx : x.LiesIn U) (hy : y.LiesIn U) :
    Nonempty (FiniteEtale.fiber x.val ≅ FiniteEtale.fiber y.val) := by
  have : ConnectedSpace U.toScheme := ‹ConnectedSpace U›
  have lift (z : Point r) (hz : z.LiesIn U) :
      ∃ a : Spec (.of k) ⟶ U.toScheme, a ≫ U.ι = z.val := by
    have h : Set.range z.val ⊆ Set.range U.ι := by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨_, hz (show w ∈ (⊤ : (Spec (.of k)).Opens) from trivial)⟩, rfl⟩
    exact ⟨_, IsOpenImmersion.lift_fac U.ι _ h⟩
  obtain ⟨a, ha⟩ := lift x hx
  obtain ⟨b, hb⟩ := lift y hy
  obtain ⟨i⟩ := PreGaloisCategory.nonempty_iso_of_exact
    (FiniteEtale.fiber a) (FiniteEtale.fiber b)
  rw [← ha, ← hb]
  exact ⟨(FiniteEtale.pullbackFiberIso U.ι a).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback U.ι) i ≪≫ FiniteEtale.pullbackFiberIso U.ι b⟩

theorem card_eventually_eq [TopologicalSpace k] [LocallyConnectedSpace X] (x : Point r) :
    ∀ᶠ y in 𝓝 x, Nat.card (project r A ⁻¹' {x}) = Nat.card (project r A ⁻¹' {y}) := by
  let z := x.val (IsLocalRing.closedPoint k)
  let U : X.Opens := ⟨connectedComponent z, isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hx : x.LiesIn U := (x.liesIn_iff U).mpr mem_connectedComponent
  filter_upwards [(isOpen_liesIn r U).mem_nhds hx] with y hy
  obtain ⟨i⟩ := fiber_iso hx hy
  exact Nat.card_congr ((geometricFiber A x).trans
    ((FintypeCat.equivEquivIso.symm (i.app A)).trans (geometricFiber A y).symm))

end Point

end Nyll.ModuliOfCurves.Comparison
