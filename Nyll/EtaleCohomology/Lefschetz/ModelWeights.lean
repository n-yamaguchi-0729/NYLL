/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.ComponentRoots
public import Nyll.EtaleCohomology.Frobenius.ProperWeights
import Nyll.EtaleCohomology.Lefschetz.Components
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-!
# Weil II for a proper model with no connectedness hypothesis

A characteristic root occurs on a connected component of the model
over the ground field. On that component the constant system gives
the upper bound, and smoothness gives purity.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius
open Stacks.EtaleCohomology EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {X X₀ : Scheme.{u}} {e : X ⟶ X₀} {c : X ⟶ Spec (.of K)} {f : X₀ ⟶ Spec (.of k)}
    [IsProper f] (sq : IsPullback e c f (specAlgebraMap k K))
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (m : ℕ) (σ : ℚ_[ℓ] →+* ℂ)

include hℓ in
private theorem weights_connected_model [ConnectedSpace X₀] :
    letI := finiteDimensional_geometricCohomology K ℓ f m
    let H := rationalEllAdicCohomologyPullback ℓ
      (geometricFrobeniusBaseChange (Over.mk f) K p q hcard) m
    IsCharpolyMixedOfWeightLE (p ^ q) σ m H ∧
      (Smooth f → IsCharpolyPureOfWeight (p ^ q) σ m H) := by
  obtain ⟨B, hX⟩ := BigEtaleSite.exists_contains X₀
  let A : B.Scheme := ⟨X₀, hX⟩
  have : ConnectedSpace A.obj := inferInstanceAs (ConnectedSpace X₀)
  have : IsNoetherian A.obj := noetherian_of_proper_over_field f
  let x := GeometricPoint.ofPoint X₀ (_root_.Classical.choice (inferInstance : Nonempty X₀))
  exact proper_geometricFrobenius_weights B A ℓ K p q hcard hℓ f x m σ

include hℓ in
/-- Geometric pullback on a proper scheme over a finite field has weights at
most its degree, and is pure in that degree for a smooth model. -/
theorem proper_modelFrobenius_weights :
    letI : IsAlgClosed K := IsAlgClosure.isAlgClosed k
    letI : IsProper c := MorphismProperty.of_isPullback sq inferInstance
    letI := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
    let H := rationalEllAdicCohomologyPullback ℓ (modelFrobenius sq p q hcard) m
    IsCharpolyMixedOfWeightLE (p ^ q) σ m H ∧
      (Smooth f → IsCharpolyPureOfWeight (p ^ q) σ m H) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have : IsProper c := MorphismProperty.of_isPullback sq inferInstance
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ c m
  constructor
  · intro z hz
    obtain ⟨U, _, _, hz'⟩ := exists_connected_component_of_isRoot sq p q hcard m σ z hz
    exact (weights_connected_model (K := K) (f := U.ι ≫ f) p q hcard hℓ m σ).1 z hz'
  · intro hs z hz
    obtain ⟨U, _, _, hz'⟩ := exists_connected_component_of_isRoot sq p q hcard m σ z hz
    exact (weights_connected_model (K := K) (f := U.ι ≫ f) p q hcard hℓ m σ).2 inferInstance z hz'

end EtaleCohomology.Lefschetz
