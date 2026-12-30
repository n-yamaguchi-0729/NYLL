/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Naturality of parallel transport for a map of covering spaces

The map on total spaces carries a lifted path to the lift of the
image path. In particular, no cartesian condition on the square is needed.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison.CoveringSquare

open scoped unitInterval

variable {E E' X Y : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace X] [TopologicalSpace Y] {p : E → X} {q : E' → Y}
  (f : C(X, Y)) (a : C(E, E')) (w : ∀ z, q (a z) = f (p z))

/-- The map on fibers of a continuous commutative square. -/
def atPoint (x : X) (z : p ⁻¹' {x}) : q ⁻¹' {f x} :=
  ⟨a z, (w z).trans (congrArg f z.property)⟩

/-- Path transport commutes with every square of covering spaces. -/
theorem natural (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (z : p ⁻¹' {x}) :
    atPoint f a w y (hp.monodromy γ z) =
      hq.monodromy (γ.map f) (atPoint f a w x z) := by
  obtain ⟨γ⟩ := γ
  let Γ : C(I, E) := hp.liftPath γ.toContinuousMap z (γ.source.trans z.property.symm)
  have hΓ : p ∘ Γ = γ := hp.liftPath_lifts γ.toContinuousMap _ _
  have hΓ₀ : Γ 0 = z := hp.liftPath_zero _ _ _
  have h : q ∘ a.comp Γ = γ.map f.continuous := by
    funext t
    exact (w (Γ t)).trans (congrArg f (congrFun hΓ t))
  apply Subtype.ext
  exact (hq.monodromy_eq_apply_one (γ := γ.map f.continuous) (Γ := a.comp Γ)
    (e := atPoint f a w x z) h (congrArg a hΓ₀)).symm

end Nyll.ModuliOfCurves.Comparison.CoveringSquare
