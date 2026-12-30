/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorSquare
public import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationDual
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Tactic.FinCases

/-! # Transport of the power and exterior representations through actual coordinates -/

public section

namespace JannsenWingberg

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

/-- An actual equivalence of representations induces an equivalence of their
second exterior powers, using the existing exterior-power map. -/
@[expose] noncomputable def exteriorSquareRepresentationEquiv (e : ρ.Equiv σ) :
    (exteriorSquareRepresentation ρ).Equiv (exteriorSquareRepresentation σ) := by
  let L : (⋀[R]^2 V) ≃ₗ[R] (⋀[R]^2 W) :=
    LinearEquiv.ofBijective (exteriorPower.map 2 e.toLinearMap)
      ⟨exteriorPower.map_injective e.toLinearEquiv.symm.toLinearMap
          e.toLinearEquiv.symm_comp,
        exteriorPower.map_surjective e.surjective⟩
  refine Representation.Equiv.mk L fun g => ?_
  change (exteriorPower.map 2 e.toLinearMap).comp (exteriorPower.map 2 (ρ g)) =
    (exteriorPower.map 2 (σ g)).comp (exteriorPower.map 2 e.toLinearMap)
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  exact congrArg (exteriorPower.map 2) (e.isIntertwining' g)

/-- Exterior coordinate transport applies the original equivalence to each vector. -/
theorem exteriorSquareRepresentationEquiv_apply_ιMulti
    (e : ρ.Equiv σ) (x : Fin 2 → V) :
    exteriorSquareRepresentationEquiv e (exteriorPower.ιMulti R 2 x) =
      exteriorPower.ιMulti R 2 (e ∘ x) :=
  exteriorPower.map_apply_ιMulti e.toLinearMap x

/-- Transport the power coordinate and exterior coordinate together. -/
@[expose] noncomputable def powerExteriorRepresentationEquiv (e : ρ.Equiv σ) :
    (ρ.prod (exteriorSquareRepresentation ρ)).Equiv
      (σ.prod (exteriorSquareRepresentation σ)) :=
  e.prodCongr (exteriorSquareRepresentationEquiv e)

/-- The transported pair retains the original power vector and exterior map. -/
theorem powerExteriorRepresentationEquiv_apply
    (e : ρ.Equiv σ) (v : V) (w : ⋀[R]^2 V) :
    powerExteriorRepresentationEquiv e (v, w) =
      (e v, exteriorPower.map 2 e.toLinearMap w) := rfl

variable {A : Type*} [AddCommGroup A] [Module R A] {τ : Representation R G A}

/-- Change only the first-coordinate domain of the given power/exterior map. Its
target module and target representation remain the same actual values. -/
@[expose] noncomputable def transportPowerExteriorMap (e : ρ.Equiv σ)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap τ) :
    (σ.prod (exteriorSquareRepresentation σ)).IntertwiningMap τ :=
  θ.comp (powerExteriorRepresentationEquiv e).symm.toIntertwiningMap

/-- Evaluation on the transported coordinate pair is the original map evaluation. -/
theorem transportPowerExteriorMap_apply (e : ρ.Equiv σ)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap τ)
    (v : V) (w : ⋀[R]^2 V) :
    transportPowerExteriorMap e θ (powerExteriorRepresentationEquiv e (v, w)) =
      θ (v, w) :=
  congrArg θ ((powerExteriorRepresentationEquiv e).symm_apply_apply (v, w))

/-- The transported map retains every original power calculation. -/
theorem transportPowerExteriorMap_apply_power (e : ρ.Equiv σ)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap τ) (v : V) :
    transportPowerExteriorMap e θ (e v, 0) = θ (v, 0) := by
  have h := transportPowerExteriorMap_apply e θ v 0
  rw [powerExteriorRepresentationEquiv_apply, map_zero] at h
  exact h

/-- The transported map retains every original commutator calculation. -/
theorem transportPowerExteriorMap_apply_exterior (e : ρ.Equiv σ)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap τ) (v w : V) :
    transportPowerExteriorMap e θ (0, exteriorPower.ιMulti R 2 ![e v, e w]) =
      θ (0, exteriorPower.ιMulti R 2 ![v, w]) := by
  have h := transportPowerExteriorMap_apply e θ 0 (exteriorPower.ιMulti R 2 ![v, w])
  rw [powerExteriorRepresentationEquiv_apply, map_zero, exteriorPower.map_apply_ιMulti] at h
  have hPair : e.toLinearMap ∘ (![v, w] : Fin 2 → V) = ![e v, e w] := by
    funext i
    fin_cases i <;> rfl
  rw [hPair] at h
  exact h

/-- Transport through the actual coordinate equivalence preserves surjectivity. -/
theorem transportPowerExteriorMap_surjective (e : ρ.Equiv σ)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap τ)
    (hθ : Function.Surjective θ) : Function.Surjective (transportPowerExteriorMap e θ) :=
  hθ.comp (powerExteriorRepresentationEquiv e).symm.surjective

end JannsenWingberg
