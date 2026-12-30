/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.EvalFunPullbackPurelyInseparable
public import Nyll.AlgebraicCurves.Divisors.Maps.EvaluationMaps
public import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
public import Nyll.JacobianVarieties.WeilPairing.Datum

/-! # Adjointness along a finite field map

Every fibre above the first support lies in the first support upstairs.
Thus both test functions are regular on the opposite supports. No global
rationality assumption upstairs is needed for either norm identity.
-/

public section

namespace AlgebraicCurve.WeilDatum

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    (u : F →ₐ[K] F') (hu : u.toRingHom.IsIntegral) (hfin : FiniteAlong K u)

include hfin

omit [HasPrincipalDivisors K F] in
private theorem compareValues
    (mode : SeparableAlong K u ∨ ((let : Algebra F F' := algebraAlong u; IsPurelyInseparable F F') ∧
      FundamentalIdentityAlong K u hu))
    (split : ∀ v : Place K F, v.IsRational)
    {n : ℕ} (up : WeilDatum K F' n) (down : WeilDatum K F n)
    (pull : up.D₁ = Divisor.pullbackAlong u hu down.D₁) (map : up.f₁ = u down.f₁)
    (push : down.D₂ = Divisor.pushforwardAlong u hu up.D₂)
    (norm : down.f₂ = (let : Algebra F F' := algebraAlong u; Algebra.norm F up.f₂)) :
    up.pairing = down.pairing := by
  classical
  let : Algebra F F' := algebraAlong u
  have : IsScalarTower K F F' := isScalarTower_along u
  have : Algebra.IsIntegral F F' := isIntegral_along u hu
  have : Module.Finite F F' := hfin
  have lift (v : Place K F) (hv : v ∈ down.D₁.support) (w : Place K F') (hw : w ∈ v.fiber F') :
      w ∈ up.D₁.support := by
    rw [pull]
    change w ∈ (Divisor.pullback F' down.D₁).support
    rw [Divisor.support_pullback_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨v, hv, hw⟩
  have safe (v : Place K F) (hv : v ∈ down.D₁.support) (w : Place K F') (hw : w ∈ v.fiber F') :
      w.ord up.f₂ = 0 :=
    up.right.regular w (Finset.disjoint_left.mp up.apart (lift v hv w hw))
  have rational (v : Place K F) (hv : v ∈ down.D₁.support)
      (w : Place K F') (hw : w ∈ v.fiber F') : w.IsRational := up.left.split w (lift v hv w hw)
  rw [pairing, pairing, pull, push, map, norm]
  refine congrArg₂ (· / ·) (Divisor.evalFun_algebraMap_pushforward down.f₁_ne_zero up.D₂
    up.right.split (fun w _ => split (w.restrict F)) ?_) ?_
  · intro w hw
    exact down.left.regular _ fun hv =>
      Finset.disjoint_left.mp up.apart (lift _ hv w (Place.mem_fiber.mpr rfl)) hw
  · rcases mode with sep | ⟨pi, identity⟩
    · have : Algebra.IsSeparable F F' := sep
      exact Divisor.evalFun_pullback up.f₂_ne_zero down.D₁ down.left.split rational safe
    · have : IsPurelyInseparable F F' := pi
      have : FundamentalIdentity K F F' := identity
      exact Divisor.evalFun_pullback_of_isPurelyInseparable up.f₂_ne_zero down.D₁
        down.left.split rational safe

omit [HasPrincipalDivisors K F] in
/-- Pullback and pushforward are adjoint for a finite separable extension. -/
theorem pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_separableAlong
    (hsep : SeparableAlong K u)
    (hratF : ∀ v : Place K F, v.IsRational) (_hratF' : ∀ w : Place K F', w.IsRational)
    {n : ℕ} (d : WeilDatum K F' n) (d₀ : WeilDatum K F n)
    (hD₁ : d.D₁ = Divisor.pullbackAlong u hu d₀.D₁) (hf₁ : d.f₁ = u d₀.f₁)
    (hD₂ : d₀.D₂ = Divisor.pushforwardAlong u hu d.D₂)
    (hf₂ : d₀.f₂ = (let _ : Algebra F F' := algebraAlong u; Algebra.norm F d.f₂)) :
    d.pairing = d₀.pairing := by
  exact compareValues u hu hfin (.inl hsep) hratF d d₀ hD₁ hf₁ hD₂ hf₂

omit [HasPrincipalDivisors K F] in
/-- Pullback and pushforward are adjoint for a finite purely inseparable extension. -/
theorem pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_isPurelyInseparable
    (hpi : let _ : Algebra F F' := algebraAlong u; IsPurelyInseparable F F')
    (hFI : FundamentalIdentityAlong K u hu)
    (hratF : ∀ v : Place K F, v.IsRational) (_hratF' : ∀ w : Place K F', w.IsRational)
    {n : ℕ} (d : WeilDatum K F' n) (d₀ : WeilDatum K F n)
    (hD₁ : d.D₁ = Divisor.pullbackAlong u hu d₀.D₁) (hf₁ : d.f₁ = u d₀.f₁)
    (hD₂ : d₀.D₂ = Divisor.pushforwardAlong u hu d.D₂)
    (hf₂ : d₀.f₂ = (let _ : Algebra F F' := algebraAlong u; Algebra.norm F d.f₂)) :
    d.pairing = d₀.pairing := by
  exact compareValues u hu hfin (.inr ⟨hpi, hFI⟩) hratF d d₀ hD₁ hf₁ hD₂ hf₂

end AlgebraicCurve.WeilDatum
