/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarAmbientKernel
import Nyll.JannsenWingberg.Cohomology.TwistedBockstein
import Nyll.JannsenWingberg.Cohomology.IntegralTwistedBockstein

/-! # Projection of powers and commutators to the marked scalar kernel -/

public section
noncomputable section

namespace JannsenWingberg.Model

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod p
local notation "R₂" => ZMod (p ^ 2)

private theorem nsmul_eq_inclusion_reduction (x : R₂) :
    p • x = modPSquareInclusion p (modPSquareReduction p x) := by
  have hOne : modPSquareInclusion p 1 = (p : R₂) := by
    simpa only [Nat.cast_one, mul_one] using modPSquareInclusion_natCast p 1
  simpa only [one_mul, hOne, nsmul_eq_mul] using modPSquareInclusion_mul p 1 x

variable {S Δ : Type*} [Group S] [Group Δ]

/-- A `p`-th power in the marked scalar target is the inclusion of the two
reduced scalar coordinates, with zero regular coordinate. -/
theorem scalarTargetKernelCoordinates_pow_prime (q : S →* Δ) (β : Δ →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker) (x : (scalarRegularTargetProjection p q β).ker) :
    let y := scalarTargetReduction p q β eC x
    scalarTargetKernelCoordinates p q β eC (x ^ p) =
      (Multiplicative.ofAdd (modPSquareInclusion p y.1.toAdd),
        Multiplicative.ofAdd (modPSquareInclusion p y.2.toAdd.1, 0)) := by
  let c := scalarTargetKernelCoordinates p q β eC
  let z := c x
  change c (x ^ p) = _
  rw [map_pow]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    change p • z.1.toAdd = modPSquareInclusion p (modPSquareReduction p z.1.toAdd)
    exact nsmul_eq_inclusion_reduction p _
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change p • z.2.toAdd.1 = modPSquareInclusion p (modPSquareReduction p z.2.toAdd.1)
      exact nsmul_eq_inclusion_reduction p _
    · funext i
      change p • z.2.toAdd.2 i = 0
      exact ZModModule.char_nsmul_eq_zero (n := p) _

/-- The two-coordinate kernel equivalence sends the scalar reduction of a marked
element to its `p`-th power in the scalar target. -/
theorem scalarAmbientKernelEquiv_scalarReduction_eq_pow {Q : Type*} [Group Q]
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    (f : ScalarRegularTarget p q β →* Q)
    (hLe : f.ker ≤ (scalarRegularTargetProjection p q β).ker)
    (e : Multiplicative (R × R) ≃* f.ker)
    (he : ∀ a, scalarTargetKernelCoordinates p q β eC ⟨(e a).val, hLe (e a).property⟩ =
      (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
        Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0)))
    (x : (scalarRegularTargetProjection p q β).ker) :
    let y := scalarTargetReduction p q β eC x
    (e (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))).val = x.val ^ p := by
  intro y
  let N := (scalarRegularTargetProjection p q β).ker
  let w := e (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))
  let z : N := ⟨w.val, hLe w.property⟩
  have hcoord : scalarTargetKernelCoordinates p q β eC z =
      scalarTargetKernelCoordinates p q β eC (x ^ p) :=
    (he (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))).trans
      (scalarTargetKernelCoordinates_pow_prime p q β eC x).symm
  exact congrArg (fun v : N => v.val) ((scalarTargetKernelCoordinates p q β eC).injective hcoord)

/-- The model scalar quotient kills the commutator of any two lifts into its marked kernel. -/
theorem map_commutator_eq_one_in_scalarTarget {E : Type*} [Group E]
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    (Φ : E →* ScalarRegularTarget p q β) (x y : E)
    (hx : Φ x ∈ (scalarRegularTargetProjection p q β).ker)
    (hy : Φ y ∈ (scalarRegularTargetProjection p q β).ker) : Φ ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  let N := (scalarRegularTargetProjection p q β).ker
  exact congrArg (fun v : N => v.val)
    ((scalarTargetReduction_properties p q β eC).2.1 ⟨Φ x, hx⟩ ⟨Φ y, hy⟩).eq

end JannsenWingberg.Model


namespace JannsenWingberg.Model

open scoped commutatorElement

variable (Q : ℕ+) (I : Type*)

local notation "R" => ZMod (Q : ℕ)
local notation "R₂" => ZMod ((Q : ℕ) ^ 2)

private theorem nsmul_eq_integralInclusion_reduction (x : R₂) :
    (Q : ℕ) • x = integralSquareInclusion Q (integralSquareReduction Q x) := by
  have hOne : integralSquareInclusion Q 1 = ((Q : ℕ) : R₂) := by
    simpa only [Nat.cast_one, mul_one] using integralSquareInclusion_natCast Q 1
  simpa only [one_mul, hOne, nsmul_eq_mul] using integralSquareInclusion_mul Q 1 x

/-- In the original positive-coefficient kernel coordinates, a Q-th power is
exactly the inclusion of the two reduced scalar coordinates. The arbitrary
regular index includes all Fin n copies and is killed by that power. -/
theorem scalarKernelCoordinates_pow_of_pos
    {E : Type*} [Group E] (c : E ≃* ScalarKernelCoordinates (Q : ℕ) I) (x : E) :
    let y := scalarCoordinateReduction (Q : ℕ) I (c x)
    c (x ^ (Q : ℕ)) =
      (Multiplicative.ofAdd (integralSquareInclusion Q y.1.toAdd),
        Multiplicative.ofAdd (integralSquareInclusion Q y.2.toAdd.1, 0)) := by
  intro y
  rw [map_pow]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    exact nsmul_eq_integralInclusion_reduction Q (c x).1.toAdd
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact nsmul_eq_integralInclusion_reduction Q (c x).2.toAdd.1
    · funext i
      exact ZModModule.char_nsmul_eq_zero (n := (Q : ℕ)) ((c x).2.toAdd.2 i)

/-- The actual scalar-kernel equivalence reads Q-th powers from the same
coordinate reduction, for any supplied ambient scalar quotient. -/
theorem scalarAmbientKernelEquiv_scalarReduction_eq_pow_of_coordinates
    {E F : Type*} [Group E] [Group F] (N : Subgroup E)
    (c : N ≃* ScalarKernelCoordinates (Q : ℕ) I) (f : E →* F) (hLe : f.ker ≤ N)
    (e : Multiplicative (R × R) ≃* f.ker)
    (he : ∀ a, c ⟨(e a).val, hLe (e a).property⟩ =
      (Multiplicative.ofAdd (integralSquareInclusion Q a.toAdd.1),
        Multiplicative.ofAdd (integralSquareInclusion Q a.toAdd.2, 0))) (x : N) :
    let y := scalarCoordinateReduction (Q : ℕ) I (c x)
    (e (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))).val = x.val ^ (Q : ℕ) := by
  intro y
  let w := e (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))
  let z : N := ⟨w.val, hLe w.property⟩
  have hCoordinates : c z = c (x ^ (Q : ℕ)) :=
    (he (Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd.1))).trans
      (scalarKernelCoordinates_pow_of_pos Q I c x).symm
  exact congrArg Subtype.val (c.injective hCoordinates)

/-- The original scalar kernel coordinates force every commutator landing
in that kernel to vanish, independently of the coefficient depth. -/
theorem map_commutator_eq_one_in_scalarKernel_of_coordinates
    {C E : Type*} [Group C] [Group E] (N : Subgroup E)
    (c : N ≃* ScalarKernelCoordinates (Q : ℕ) I) (Φ : C →* E) (x y : C)
    (hx : Φ x ∈ N) (hy : Φ y ∈ N) : Φ ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  have hComm : (⟨Φ x, hx⟩ : N) * ⟨Φ y, hy⟩ = ⟨Φ y, hy⟩ * ⟨Φ x, hx⟩ := by
    apply c.injective
    rw [map_mul, map_mul, mul_comm]
  exact congrArg Subtype.val hComm

end JannsenWingberg.Model
