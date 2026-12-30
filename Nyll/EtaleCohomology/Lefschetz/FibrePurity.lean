/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.ModelWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyRootsExact

/-!
# Purity on a smooth proper fibre

Transfer the weight result for a proper model to any realization of its
geometric cohomology on which Frobenius acts compatibly. In particular
the model need not be connected over the residue field.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Frobenius Stacks.EtaleCohomology EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (m : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]

include hℓ in
/-- All Frobenius eigenvalues on the indicated cohomology space have
weight equal to the cohomological degree. -/
theorem pure_of_frobenius_transport (F : Module.End ℚ_[ℓ] V)
    (L : V ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ (fieldBaseChange (Over.mk f) K) m)
    (h : ∀ x, L (F x) = rationalEllAdicCohomologyPullback ℓ
      (geometricFrobeniusBaseChange (Over.mk f) K p q hcard) m (L x))
    (σ : ℚ_[ℓ] →+* ℂ) :
    IsCharpolyPureOfWeight (p ^ q) σ m F := by
  have := finiteDimensional_geometricCohomology K ℓ f m
  have sq := IsPullback.of_hasPullback f (specAlgebraMap k K)
  have he : modelFrobenius sq p q hcard =
      geometricFrobeniusBaseChange (Over.mk f) K p q hcard := by
    apply sq.hom_ext
    · rw [modelFrobenius_comp_model]
      exact (geometricFrobeniusBaseChange_comp_fst (Over.mk f) K p q hcard).symm
    · rw [modelFrobenius_comp_base]
      exact (geometricFrobeniusBaseChange_comp_snd (Over.mk f) K p q hcard).symm
  have hp : IsCharpolyPureOfWeight (p ^ q) σ m (rationalEllAdicCohomologyPullback ℓ
      (geometricFrobeniusBaseChange (Over.mk f) K p q hcard) m) := by
    have hmodel := (proper_modelFrobenius_weights sq p q hcard hℓ m σ).2 inferInstance
    rw [he] at hmodel
    exact hmodel
  intro z hz
  exact hp z (isRoot_charpoly_map_of_injective σ (j := L.toLinearMap) h L.injective hz)

end EtaleCohomology.Lefschetz
