/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Lefschetz.LocalizedInvariants
import Nyll.EtaleCohomology.Classical.SequentialExact
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The image of the fibre restriction with rational coefficients

Use the finite-level edge theorem before taking the limit. Compactness of
finite sets gives compatible lifts in the cohomology of the total space.
The finite-level groups of the fibre need not be the reductions of a
single free lattice.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {P Y : Scheme.{u}} {i : ℕ} {G : Type*} [Group G]
    (ρ : ∀ r, Representation ℤ_[ℓ] G (finiteLevelCohomology Y ℓ r i))
    (hρ : ∀ r g x, ρ r g (finiteLevelReduction Y ℓ r i x) =
      finiteLevelReduction Y ℓ r i (ρ (r + 1) g x))

/-- The action of monodromy on the original inverse limit. -/
def integralMonodromy : Representation ℤ_[ℓ] G (ellAdicCohomology Y ℓ i) where
  toFun g :=
    { toFun := fun x => ⟨fun r => ρ r g (x.val r), fun r =>
        (hρ r g (x.val (r + 1))).symm.trans (congrArg (ρ r g) (x.property r))⟩
      map_add' := fun x y => Subtype.ext (funext fun r =>
        map_add (ρ r g) (x.val r) (y.val r))
      map_smul' := fun a x => Subtype.ext (funext fun r =>
        map_smul (ρ r g) a (x.val r)) }
  map_one' := LinearMap.ext fun x => Subtype.ext (funext fun r =>
    LinearMap.congr_fun (map_one (ρ r)) (x.val r))
  map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (funext fun r =>
    LinearMap.congr_fun (map_mul (ρ r) g h) (x.val r))

/-- An integral class is invariant exactly when all its finite projections are. -/
theorem mem_integralMonodromy_invariants_iff (y : ellAdicCohomology Y ℓ i) :
    y ∈ (integralMonodromy ρ hρ).invariants ↔ ∀ r, y.val r ∈ (ρ r).invariants := by
  constructor
  · intro hy r g
    exact congrArg (ellAdicProjection Y ℓ i r) (hy g)
  · intro hy g
    exact ellAdicCohomology_ext Y ℓ i fun r => hy r g

variable (ι : Y ⟶ P) [∀ r, Finite (finiteLevelCohomology P ℓ r i)]
    (h : ∀ r, LinearMap.range (finiteLevelCohomologyPullback ℓ ι r i) = (ρ r).invariants)

/-- Integral classes lift along restriction if and only if every finite level
lifts. The source groups are finite, so the lifts can be made compatible. -/
theorem mem_range_integral_pullback_iff (y : ellAdicCohomology Y ℓ i) :
    y ∈ LinearMap.range (ellAdicCohomologyPullback ℓ ι i) ↔
      ∀ r, y.val r ∈ LinearMap.range (finiteLevelCohomologyPullback ℓ ι r i) := by
  let f := fun r => (finiteLevelCohomologyPullback ℓ ι r i).toAddMonoidHom
  have hf (r : ℕ) (x : finiteLevelCohomology P ℓ (r + 1) i) :
      f r (finiteLevelReduction P ℓ r i x) = finiteLevelReduction Y ℓ r i (f (r + 1) x) :=
    finiteLevelCohomologyPullback_reduction ℓ ι r i x
  constructor
  · rintro ⟨x, rfl⟩ r
    exact ⟨x.val r, rfl⟩
  intro hy
  have h' := mem_range_sequentialLimitMap_iff
    (A := fun r => finiteLevelCohomology P ℓ r i) (B := fun r => finiteLevelCohomology Y ℓ r i)
    (p := fun r => finiteLevelReduction P ℓ r i) (q := fun r => finiteLevelReduction Y ℓ r i)
    f hf y
  obtain ⟨x, hx⟩ := h'.mpr (fun r => (hy r).elim fun z hz => ⟨z, hz⟩)
  exact ⟨x, ellAdicCohomology_ext Y ℓ i fun r => congrArg (ellAdicProjection Y ℓ i r) hx⟩

include h

/-- The edge theorem for integral coefficients, with no surjectivity
hypothesis on the coefficient transitions. -/
theorem range_ellAdicCohomologyPullback_eq_invariants :
    LinearMap.range (ellAdicCohomologyPullback ℓ ι i) = (integralMonodromy ρ hρ).invariants := by
  apply Submodule.ext
  intro y
  rw [mem_integralMonodromy_invariants_iff, mem_range_integral_pullback_iff]
  exact forall_congr' fun r => by rw [h r]

/-- Rational fibre restriction has image the geometric invariants. Integral
torsion in the cohomology of the fibre is allowed. -/
theorem range_rationalEllAdicCohomologyPullback_eq_invariants
    [Module.Finite ℤ_[ℓ] (ellAdicCohomology Y ℓ i)] :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ ι i) =
      (scalarExtension ℚ_[ℓ] (integralMonodromy ρ hρ)).invariants :=
  range_baseChange_eq_invariants ℚ_[ℓ] _ _
    (range_ellAdicCohomologyPullback_eq_invariants ρ hρ ι h)

end EtaleCohomology.Lefschetz
