/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPresentation
public import Nyll.JannsenWingberg.Lifting.ScalarClassTwoProjection
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Algebra.Module.ZMod

/-! # The scalar power calculation in specified first-layer coordinates

The actual quotient assembly supplies all maps and the whole-quotient
coordinate equation. This calculation retains those maps and the original
scalar evaluation equation for the coefficient comparison.
-/

public section

namespace JannsenWingberg.Model

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod p
local notation "R₂" => ZMod (p ^ 2)

/-- A first-layer action on the double type tag is represented on the original
coordinate vector space through the canonical additive equivalence. Its value
formula keeps the original action available to power and conjugation calculations. -/
theorem exists_indexedPowerRepresentationEquiv
    {G : Type*} [Group G] {d : ℕ}
    [Module R (Additive (Multiplicative (Fin d → R)))]
    (ρ : Representation R G (Additive (Multiplicative (Fin d → R)))) :
    ∃ (ρ₀ : Representation R G (Fin d → R)) (e : ρ.Equiv ρ₀),
      ∀ v, e v = v.toMul.toAdd := by
  let c : Additive (Multiplicative (Fin d → R)) ≃+ (Fin d → R) :=
    AddEquiv.additiveMultiplicative (Fin d → R)
  let L : Additive (Multiplicative (Fin d → R)) ≃ₗ[R] (Fin d → R) :=
    { c with map_smul' := ZMod.map_smul c }
  let ρ₀ : Representation R G (Fin d → R) := L.conjRingEquiv.toMonoidHom.comp ρ
  let e : ρ.Equiv ρ₀ := Representation.Equiv.mk L (by
    intro g
    apply LinearMap.ext
    intro v
    change L (ρ g v) = L (ρ g (L.symm (L v)))
    rw [L.symm_apply_apply])
  refine ⟨ρ₀, e, ?_⟩
  intro v
  rfl

/-- The linearization of a specified scalar kernel map has the ordered scalar
power coordinates. All maps, including the scalar kernel equivalence and the
power/commutator map, are the values supplied by the caller. -/
theorem scalarPowerProjection_comp_indexedCoordinates
    {C B S Δ Q : Type*} [Group C] [CommGroup B] [Group S] [Group Δ] [Group Q]
    [Module R (Additive B)] {d : ℕ} (ν : Fin d ≃ Option (Option Δ))
    (q₀ : C →* Multiplicative (Fin d → R)) (hq₀ : Function.Surjective q₀) (ι : B →* C)
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    (f : ScalarRegularTarget p q β →* Q)
    (hLe : f.ker ≤ (scalarRegularTargetProjection p q β).ker)
    (e : Multiplicative (R × R) ≃* f.ker)
    (he : ∀ a, scalarTargetKernelCoordinates p q β eC ⟨(e a).val, hLe (e a).property⟩ =
      (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
        Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0)))
    (Φ : C →* ScalarRegularTarget p q β)
    (hΦ : ∀ x, Φ x ∈ (scalarRegularTargetProjection p q β).ker)
    (aMul : B →* Multiplicative (R × R))
    (hEval : ∀ b, (e (aMul b)).val = Φ (ι b))
    (hCoordinates : ∀ x, q₀ x = scalarFirstCoordinatesPi p ν
      (scalarTargetReduction p q β eC ⟨Φ x, hΦ x⟩))
    (θ : ((Fin d → R) × ⋀[R]^2 (Fin d → R)) →ₗ[R] Additive B)
    (hPow : ∀ x, ι (θ (Additive.ofMul (q₀ x), 0)).toMul = x ^ p)
    (hComm : ∀ x y, ι (θ (0, exteriorPower.ιMulti R 2
      ![Additive.ofMul (q₀ x), Additive.ofMul (q₀ y)])).toMul = ⁅x, y⁆) :
    let a : Additive B →ₗ[R] R × R :=
      (MonoidHom.toAdditiveLeft aMul).toZModLinearMap p
    let l : (Fin d → R) →ₗ[R] R × R :=
      (LinearMap.proj (ν.symm none)).prod (LinearMap.proj (ν.symm (some none)))
    a.comp θ = l.comp (LinearMap.fst R (Fin d → R) (⋀[R]^2 (Fin d → R))) := by
  intro a l
  let : Module R (Additive (Multiplicative (Fin d → R))) :=
    inferInstanceAs (Module R (Fin d → R))
  have ha (b : Additive B) :
      (e (Multiplicative.ofAdd (a b))).val = Φ (ι b.toMul) := hEval b.toMul
  have hl (x : C) :
      let z := scalarTargetReduction p q β eC ⟨Φ x, hΦ x⟩
      l (Additive.ofMul (q₀ x)) = (z.1.toAdd, z.2.toAdd.1) := by
    intro z
    change ((q₀ x).toAdd (ν.symm none), (q₀ x).toAdd (ν.symm (some none))) =
      (z.1.toAdd, z.2.toAdd.1)
    rw [hCoordinates x]
    apply Prod.ext
    · change (scalarFirstCoordinatesPi p ν z).toAdd (ν.symm none) = z.1.toAdd
      rw [scalarFirstCoordinatesPi_apply, ν.apply_symm_apply, Option.elim_none]
    · change (scalarFirstCoordinatesPi p ν z).toAdd (ν.symm (some none)) = z.2.toAdd.1
      rw [scalarFirstCoordinatesPi_apply, ν.apply_symm_apply, Option.elim_some, Option.elim_none]
  have hProjection :=
    scalarPowerProjection_comp_classTwoPowerCommutator p
      (C := C) (B := B) (V := Multiplicative (Fin d → R))
      (S := S) (Δ := Δ) (Q := Q)
      q₀ hq₀ ι q β eC f hLe e he Φ hΦ a ha l hl θ hPow hComm
  exact hProjection

end JannsenWingberg.Model
