/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorSquare
public import Nyll.JannsenWingberg.Lifting.ClassTwoPowerCommutatorMap

/-! # Equivariance of the power and exterior-square map -/

public section

namespace JannsenWingberg

open scoped commutatorElement

variable {p : ℕ} {C V B : Type*} [Group C] [CommGroup V] [CommGroup B]
  [Module (ZMod p) (Additive V)] [Module (ZMod p) (Additive B)]

local notation "R" => ZMod p
local notation "D" => Additive V
local notation "A" => Additive B
local notation "W" => D × ⋀[R]^2 D

/-- Linear maps out of the power module and exterior square are determined by
pure power coordinates and pairs of exterior generators. -/
theorem classTwoPowerCommutatorLinearMap_ext {f g : W →ₗ[R] A}
    (hP : ∀ x : D, f (x, 0) = g (x, 0))
    (hC : ∀ x y : D, f (0, exteriorPower.ιMulti R 2 ![x, y]) =
      g (0, exteriorPower.ιMulti R 2 ![x, y])) : f = g := by
  have hL : f.comp (LinearMap.inl R D (⋀[R]^2 D)) =
      g.comp (LinearMap.inl R D (⋀[R]^2 D)) := LinearMap.ext hP
  have hR : f.comp (LinearMap.inr R D (⋀[R]^2 D)) =
      g.comp (LinearMap.inr R D (⋀[R]^2 D)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hv : (![v 0, v 1] : Fin 2 → D) = v := by
      funext i
      fin_cases i <;> rfl
    simpa only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.inr_apply, hv]
      using hC (v 0) (v 1)
  calc
    f = (f.comp (LinearMap.inl R D (⋀[R]^2 D))).coprod
        (f.comp (LinearMap.inr R D (⋀[R]^2 D))) := (LinearMap.coprod_comp_inl_inr f).symm
    _ = (g.comp (LinearMap.inl R D (⋀[R]^2 D))).coprod
        (g.comp (LinearMap.inr R D (⋀[R]^2 D))) := by rw [hL, hR]
    _ = g := LinearMap.coprod_comp_inl_inr g

/-- The canonical power and commutator map intertwines the induced actions on the
first layer, its exterior square, and the central kernel. Each acting element can be
represented by any automorphism that induces the two given actions. -/
theorem exists_classTwoPowerCommutatorIntertwining
    {S : Type*} [Group S] (hp : Odd p)
    (q : C →* V) (hq : Function.Surjective q) (ι : B →* C) (hι : Function.Injective ι)
    (hRange : ι.range = q.ker) (hCentral : ι.range ≤ Subgroup.center C)
    (τ : S → C ≃* C) (ρ : Representation R S D) (σ : Representation R S A)
    (hρ : ∀ g x, ρ g (Additive.ofMul (q x)) = Additive.ofMul (q (τ g x)))
    (hσ : ∀ g a, ι (σ g a).toMul = τ g (ι a.toMul)) :
    ∃ θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ,
      (∀ x : C, ι (θ (Additive.ofMul (q x), 0)).toMul = x ^ p) ∧
      ∀ x y : C, ι (θ (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q x),
        Additive.ofMul (q y)])).toMul = ⁅x, y⁆ := by
  obtain ⟨f, hPow, hComm⟩ := exists_classTwoPowerCommutatorLinearMap hp q hq ι hι hRange hCentral
  refine ⟨{ toLinearMap := f, isIntertwining' := ?_ }, hPow, hComm⟩
  intro g
  apply classTwoPowerCommutatorLinearMap_ext
  · intro v
    obtain ⟨x, hx⟩ := hq v.toMul
    have hv : Additive.ofMul (q x) = v := congrArg Additive.ofMul hx
    apply (hι.comp Additive.toMul.injective)
    rw [← hv]
    change ι (f (ρ g (Additive.ofMul (q x)), exteriorPower.map 2 (ρ g) 0)).toMul =
      ι (σ g (f (Additive.ofMul (q x), 0))).toMul
    simp only [map_zero, hρ, hPow, hσ, map_pow]
  · intro v w
    obtain ⟨x, hx⟩ := hq v.toMul
    obtain ⟨y, hy⟩ := hq w.toMul
    have hv : Additive.ofMul (q x) = v := congrArg Additive.ofMul hx
    have hw : Additive.ofMul (q y) = w := congrArg Additive.ofMul hy
    apply (hι.comp Additive.toMul.injective)
    rw [← hv, ← hw]
    have hW : ρ g ∘ (![Additive.ofMul (q x), Additive.ofMul (q y)] : Fin 2 → D) =
        ![Additive.ofMul (q (τ g x)), Additive.ofMul (q (τ g y))] := by
      funext i
      fin_cases i <;> exact hρ g _
    change ι (f (ρ g 0, exteriorPower.map 2 (ρ g)
      (exteriorPower.ιMulti R 2 ![Additive.ofMul (q x), Additive.ofMul (q y)]))).toMul =
      ι (σ g (f (0, exteriorPower.ιMulti R 2 ![Additive.ofMul (q x), Additive.ofMul (q y)]))).toMul
    simp only [map_zero, exteriorPower.map_apply_ιMulti, hW, hComm, hσ, map_commutatorElement]

end JannsenWingberg
