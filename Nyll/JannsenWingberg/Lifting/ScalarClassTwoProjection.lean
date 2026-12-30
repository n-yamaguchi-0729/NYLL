/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ClassTwoPowerCommutatorEquivariance
public import Nyll.JannsenWingberg.Lifting.ScalarAmbientPowerProjection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Prod

/-! # The scalar projection of the class-two presentation -/

public section
noncomputable section

namespace JannsenWingberg.Model

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod p
local notation "R₂" => ZMod (p ^ 2)

/-- In the generator map for the second model layer, the scalar projection is
the projection to the marked scalar part of the power coordinates. -/
theorem scalarPowerProjection_comp_classTwoPowerCommutator
    {C B V S Δ Q : Type*} [Group C] [CommGroup V] [CommGroup B]
    [Module R (Additive V)] [Module R (Additive B)] [Group S] [Group Δ] [Group Q]
    (q₀ : C →* V) (hq₀ : Function.Surjective q₀) (ι : B →* C)
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    (f : ScalarRegularTarget p q β →* Q)
    (hLe : f.ker ≤ (scalarRegularTargetProjection p q β).ker)
    (e : Multiplicative (R × R) ≃* f.ker)
    (he : ∀ a, scalarTargetKernelCoordinates p q β eC ⟨(e a).val, hLe (e a).property⟩ =
      (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
        Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0)))
    (Φ : C →* ScalarRegularTarget p q β)
    (hΦ : ∀ x, Φ x ∈ (scalarRegularTargetProjection p q β).ker)
    (a : Additive B →ₗ[R] R × R)
    (ha : ∀ b, (e (Multiplicative.ofAdd (a b))).val = Φ (ι b.toMul))
    (l : Additive V →ₗ[R] R × R)
    (hl : ∀ x, let z := scalarTargetReduction p q β eC ⟨Φ x, hΦ x⟩
      l (Additive.ofMul (q₀ x)) = (z.1.toAdd, z.2.toAdd.1))
    (θ : (Additive V × ⋀[R]^2 (Additive V)) →ₗ[R] Additive B)
    (hP : ∀ x, ι (θ (Additive.ofMul (q₀ x), 0)).toMul = x ^ p)
    (hB : ∀ x y, ι (θ (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q₀ x),
      Additive.ofMul (q₀ y)])).toMul = ⁅x, y⁆) :
    a.comp θ = l.comp (LinearMap.fst R (Additive V) (⋀[R]^2 (Additive V))) := by
  let : Module R (Additive (Multiplicative (R × R))) := inferInstanceAs (Module R (R × R))
  apply classTwoPowerCommutatorLinearMap_ext (B := Multiplicative (R × R))
  · intro v
    obtain ⟨x, hx⟩ := hq₀ v.toMul
    have hv : Additive.ofMul (q₀ x) = v := congrArg Additive.ofMul hx
    change a (θ (v, 0)) = l v
    rw [← hv]
    let X : (scalarRegularTargetProjection p q β).ker := ⟨Φ x, hΦ x⟩
    have h1 : (e (Multiplicative.ofAdd (a (θ (Additive.ofMul (q₀ x), 0))))).val =
        Φ x ^ p := by rw [ha, hP, map_pow]
    have h2 : (e (Multiplicative.ofAdd (l (Additive.ofMul (q₀ x))))).val = Φ x ^ p := by
      rw [hl]
      exact scalarAmbientKernelEquiv_scalarReduction_eq_pow p q β eC f hLe e he X
    exact Multiplicative.ofAdd.injective (e.injective (Subtype.ext (h1.trans h2.symm)))
  · intro v w
    obtain ⟨x, hx⟩ := hq₀ v.toMul
    obtain ⟨y, hy⟩ := hq₀ w.toMul
    have hv : Additive.ofMul (q₀ x) = v := congrArg Additive.ofMul hx
    have hw : Additive.ofMul (q₀ y) = w := congrArg Additive.ofMul hy
    change a (θ (0, exteriorPower.ιMulti R 2 ![v, w])) = l 0
    rw [← hv, ← hw, map_zero]
    apply Multiplicative.ofAdd.injective
    apply e.injective
    apply Subtype.ext
    rw [ha, hB, show Multiplicative.ofAdd (0 : R × R) = 1 from rfl, map_one]
    exact map_commutator_eq_one_in_scalarTarget p q β eC Φ x y (hΦ x) (hΦ y)

end JannsenWingberg.Model


namespace JannsenWingberg.Model

open scoped commutatorElement

variable (Q : ℕ+) (I : Type*)

local notation "R" => ZMod (Q : ℕ)

/-- At the original coefficient Q, the same scalar quotient sends the
actual power/exterior map to the two marked power coordinates. This uses
the supplied kernel coordinates and the original quotient representatives. -/
theorem scalarPowerProjection_comp_integralClassTwoPowerCommutator
    {C B V E F : Type*} [Group C] [AddCommGroup V] [CommGroup B]
    [Module R V] [Module R (Additive B)] [Group E] [Group F]
    (q₀ : C →* Multiplicative V) (hq₀ : Function.Surjective q₀) (ι : B →* C)
    (N : Subgroup E) (c : N ≃* ScalarKernelCoordinates (Q : ℕ) I)
    (f : E →* F) (hLe : f.ker ≤ N)
    (e : Multiplicative (R × R) ≃* f.ker)
    (he : ∀ z, c ⟨(e z).val, hLe (e z).property⟩ =
      (Multiplicative.ofAdd (integralSquareInclusion Q z.toAdd.1),
        Multiplicative.ofAdd (integralSquareInclusion Q z.toAdd.2, 0)))
    (Φ : C →* E) (hΦ : ∀ x, Φ x ∈ N)
    (a : Additive B →ₗ[R] R × R)
    (ha : ∀ z, (e (Multiplicative.ofAdd (a z))).val = Φ (ι z.toMul))
    (l : V →ₗ[R] R × R)
    (hl : ∀ x, let z := scalarCoordinateReduction (Q : ℕ) I (c ⟨Φ x, hΦ x⟩)
      l (q₀ x).toAdd = (z.1.toAdd, z.2.toAdd.1))
    (θ : (V × ⋀[R]^2 V) →ₗ[R] Additive B)
    (hP : ∀ x, ι (θ ((q₀ x).toAdd, 0)).toMul = x ^ (Q : ℕ))
    (hB : ∀ x y, ι (θ (0, exteriorPower.ιMulti R 2 ![(q₀ x).toAdd,
      (q₀ y).toAdd])).toMul = ⁅x, y⁆) :
    a.comp θ = l.comp (LinearMap.fst R V (⋀[R]^2 V)) := by
  apply LinearMap.prod_ext
  · apply LinearMap.ext
    intro v
    obtain ⟨x, hx⟩ := hq₀ (Multiplicative.ofAdd v)
    have hv : (q₀ x).toAdd = v := congrArg Multiplicative.toAdd hx
    change a (θ (v, 0)) = l v
    rw [← hv]
    let X : N := ⟨Φ x, hΦ x⟩
    have h1 : (e (Multiplicative.ofAdd (a (θ ((q₀ x).toAdd, 0))))).val =
        Φ x ^ (Q : ℕ) := by rw [ha, hP, map_pow]
    have h2 : (e (Multiplicative.ofAdd (l (q₀ x).toAdd))).val =
        Φ x ^ (Q : ℕ) := by
      rw [hl]
      exact scalarAmbientKernelEquiv_scalarReduction_eq_pow_of_coordinates Q I N c f hLe e he X
    exact Multiplicative.ofAdd.injective (e.injective (Subtype.ext (h1.trans h2.symm)))
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hv : (![v 0, v 1] : Fin 2 → V) = v :=
      funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    change a (θ (0, exteriorPower.ιMulti R 2 v)) = l 0
    rw [← hv]
    obtain ⟨x, hx⟩ := hq₀ (Multiplicative.ofAdd (v 0))
    obtain ⟨y, hy⟩ := hq₀ (Multiplicative.ofAdd (v 1))
    have hxV : (q₀ x).toAdd = v 0 := congrArg Multiplicative.toAdd hx
    have hyV : (q₀ y).toAdd = v 1 := congrArg Multiplicative.toAdd hy
    rw [← hxV, ← hyV, map_zero]
    apply Multiplicative.ofAdd.injective
    apply e.injective
    apply Subtype.ext
    rw [ha, hB, show Multiplicative.ofAdd (0 : R × R) = 1 from rfl, map_one]
    exact map_commutator_eq_one_in_scalarKernel_of_coordinates Q I N c Φ x y (hΦ x) (hΦ y)

end JannsenWingberg.Model
