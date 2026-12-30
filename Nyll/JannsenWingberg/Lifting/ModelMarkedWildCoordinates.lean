/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelMarkedScalarRestriction

/-! # The marked first coordinates of pure wild generators -/

public section

namespace JannsenWingberg.Model

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)

local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)

variable (J : OpenNormalSubgroup (TamePresentation.Carrier p)) {S : Type*} [Group S]

local notation "Δ" => T ⧸ J.toSubgroup
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))

/-- The first coordinate chart of a pure wild element has zero unramified coordinate
and reduces exactly the cyclotomic coordinate. -/
theorem markedScalarFirstMap_pure_wild
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x))
    (x : X) (u : R₂) (v : Δ → ZMod p)
    (_hx : Φ x.val = SemidirectProduct.inl (Multiplicative.ofAdd (u, v))) :
    markedScalarFirstMap p h J q β eC Φ hΦ x =
      (1, Multiplicative.ofAdd (modPSquareReduction p u, v)) := by
  let ρ := scalarRegularTargetProjection p q β
  let y : ρ.ker := ⟨SemidirectProduct.inl (Multiplicative.ofAdd (u, v)), map_one q⟩
  have hy : (⟨Φ x.val, (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ : ρ.ker) = y :=
    Subtype.ext _hx
  have hY : scalarTargetKernelCoordinates p q β eC y =
      (1, Multiplicative.ofAdd (u, v)) := by
    apply Prod.ext
    · exact map_one eC.symm
    · rfl
  rw [markedScalarFirstMap_apply, hy]
  change scalarCoordinateReduction p Δ (scalarTargetKernelCoordinates p q β eC y) = _
  rw [hY]
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd (map_zero (modPSquareReduction p))
  · rfl

/-- Conjugates of a pure regular element still have zero scalar coordinates. Their
regular profiles are the right translates by the marked tame elements. -/
theorem markedScalarFirstMap_conj_pure_regular
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (η : T →* S)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x))
    (_hSec : ∀ t : T, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (_hη : ∀ t : T, q (η t) = quotientProj J t)
    (x : X) (v : Δ → ZMod p)
    (_hx : Φ x.val = SemidirectProduct.inl (Multiplicative.ofAdd ((0 : R₂), v))) (t : T) :
    markedScalarFirstMap p h J q β eC Φ hΦ (MulAut.conjNormal (tameSection p h t) x) =
      (1, Multiplicative.ofAdd (0, fun i => v (i * quotientProj J t))) := by
  let w : ScalarRegularCoefficients p Δ := (0, v)
  have hAction : scalarRegularAction p q β (η t) w =
      (0, fun i => v (i * quotientProj J t)) := by
    apply Prod.ext
    · exact mul_zero (β (q (η t)) : R₂)
    · exact congrArg (fun a : Δ => fun i => v (i * a)) (_hη t)
  have hImage : Φ (MulAut.conjNormal (tameSection p h t) x).val =
      SemidirectProduct.inl
        (Multiplicative.ofAdd ((0 : R₂), fun i => v (i * quotientProj J t))) := by
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, _hSec, _hx, ← map_inv,
      ← SemidirectProduct.inl_aut]
    exact congrArg SemidirectProduct.inl (congrArg Multiplicative.ofAdd hAction)
  rw [markedScalarFirstMap_pure_wild p h J q β eC Φ hΦ _ 0 _ hImage,
    map_zero (modPSquareReduction p)]

end JannsenWingberg.Model
