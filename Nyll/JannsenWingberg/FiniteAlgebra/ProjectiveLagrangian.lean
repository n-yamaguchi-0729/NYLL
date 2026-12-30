/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicRepresentation
public import Mathlib.Algebra.Module.Projective
import Nyll.JannsenWingberg.FiniteAlgebra.HyperbolicSplitting
import Nyll.JannsenWingberg.FiniteAlgebra.TwistedDualProjectivity

/-! # Projective stable Lagrangians yield hyperbolic representations -/

public section

namespace Representation

open scoped MonoidAlgebra

universe u v w z

variable {k : Type u} [Field k] {G : Type v} [Group G]

private def actionLinearEquiv {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) (g : G) : M ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

/-- A projective stable Lagrangian for a perfect alternating pairing gives
an equivariant hyperbolic isometry extending the original inclusion. -/
theorem exists_hyperbolic_isometry_of_projective_lagrangian [Finite G]
    {L : Type w} {M : Type z} [AddCommGroup L] [Module k L] [Finite L]
    [AddCommGroup M] [Module k M]
    (τ : Representation k G k) (ρL : Representation k G L) (ρ : Representation k G M)
    [Module.Projective k[G] ρL.asModule]
    (η : G →* kˣ) (hτ : ∀ g x, τ g x = (η g : k) * x) (hTwo : (2 : k) ≠ 0)
    (b : M ≃ₗ[k] Module.Dual k M) (hb : ∀ x, b x x = 0)
    (hEquiv : ∀ g x y, b (ρ g x) (ρ g y) = (η g : k) * b x y)
    (i : ρL.IntertwiningMap ρ) (hi : Function.Injective i)
    (hExact : (b.toLinearMap.flip.compl₂ i.toLinearMap).ker = i.toLinearMap.range) :
    ∃ e : (hyperbolic τ ρL).Equiv ρ, (∀ x, e (x, 0) = i x) ∧
      ∀ x y, b (e x) (e y) = hyperbolicForm x y := by
  let D := ρL.linHom τ
  let b₀ : LinearMap.BilinForm k M := b.toLinearMap
  have ha : b₀.IsAlt := hb
  let q : M →ₗ[k] Module.Dual k L := b₀.flip.compl₂ i.toLinearMap
  have hI (g : G) (x : L) : i (ρL g x) = ρ g (i x) :=
    DFunLike.congr_fun (i.isIntertwining' g) x
  have hInv (g : G) (x : L) : ρL g (ρL g⁻¹ x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  let qI : ρ.IntertwiningMap D :=
    { toLinearMap := q
      isIntertwining' g := LinearMap.ext fun m => LinearMap.ext fun x => by
        change b (i x) (ρ g m) = τ g (b (i (ρL g⁻¹ x)) m)
        have h := hEquiv g (i (ρL g⁻¹ x)) m
        rw [← hI, hInv] at h
        exact h.trans (hτ g _).symm }
  have hSurj : Function.Surjective q := by
    let d := i.toLinearMap.dualMap
    have hd : Function.Surjective d := LinearMap.dualMap_surjective_of_injective hi
    intro f
    obtain ⟨F, hF⟩ := hd (-f)
    refine ⟨b.symm F, LinearMap.ext fun x => ?_⟩
    have hFx : F (i x) = -f x := DFunLike.congr_fun hF x
    change b₀ (i x) (b.symm F) = f x
    rw [← ha.neg_eq (b.symm F) (i x)]
    change -(b (b.symm F) (i x)) = f x
    rw [b.apply_symm_apply, hFx, neg_neg]
  let qA : ρ.asModule →ₗ[k[G]] D.asModule :=
    IntertwiningMap.equivLinearMapAsModule ρ D qI
  have hSurjA : Function.Surjective qA := hSurj
  let : Module.Projective k[G] D.asModule := projective_linHom_of_projective τ ρL η hτ
  obtain ⟨jA, hjA⟩ := qA.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hSurjA)
  let j := (IntertwiningMap.equivLinearMapAsModule D ρ).symm jA
  have hj : Function.RightInverse j.toLinearMap q := fun f => DFunLike.congr_fun hjA f
  have hjG (g : G) (f : Module.Dual k L) : j (D g f) = ρ g (j f) :=
    DFunLike.congr_fun (j.isIntertwining' g) f
  have hD (g : G) (f : Module.Dual k L) (x : L) : D g f (ρL g x) = (η g : k) * f x := by
    change τ g (f (ρL g⁻¹ (ρL g x))) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, hτ]
    rfl
  let half := (2 : k)⁻¹
  have hHalf : half + half = 1 := by
    change (2 : k)⁻¹ + (2 : k)⁻¹ = 1
    rw [← two_mul, mul_inv_cancel₀ hTwo]
  let : FiniteDimensional k L := Module.Finite.of_finite
  obtain ⟨e, he, heG, hbG⟩ :=
    ProCGroups.FiniteAlgebra.exists_equivariant_hyperbolic_isometry_of_split_lagrangian
      b₀ ha i.toLinearMap hi hExact j.toLinearMap hj half hHalf
      (actionLinearEquiv ρL) (actionLinearEquiv ρ) (actionLinearEquiv D)
      (fun g => (η g : k)) hD hEquiv hI hjG
  let f : (hyperbolic τ ρL).Equiv ρ :=
    Representation.Equiv.mk e fun g => LinearMap.ext fun x => heG g x.1 x.2
  exact ⟨f, he, hbG⟩

end Representation
