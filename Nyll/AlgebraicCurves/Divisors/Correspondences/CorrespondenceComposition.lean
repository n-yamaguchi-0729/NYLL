/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.MapComposition
public import Nyll.AlgebraicCurves.Divisors.Correspondences.CorrespondenceFibers
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationInertia
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong
public import Nyll.AlgebraicCurves.Geometry.OneLeDeg

/-! # Refining the middle field of a correspondence -/

@[expose] public section

namespace AlgebraicCurve.Divisor

/-- Once the two legs have been refined by the same cover, only the
push–pull operator on its source enters the comparison. -/
private theorem refine_span {k X Y Z : Type*} [Field k] [Field X] [Field Y] [Field Z]
    [Algebra k X] [Algebra k Y] [Algebra k Z]
    [HasPrincipalDivisors k Y] [HasPrincipalDivisors k Z]
    (a b : X →ₐ[k] Y) (p : Y →ₐ[k] Z) (a' b' : X →ₐ[k] Z)
    (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
    (hp : p.toRingHom.IsIntegral) (ha' : a'.toRingHom.IsIntegral) (hb' : b'.toRingHom.IsIntegral)
    (left : p.comp a = a') (right : p.comp b = b')
    (d : ℕ) (trace : ∀ e, pushforwardAlong p hp (pullbackAlong p hp e) = d • e)
    (x : Divisor k X) :
    correspondence a' b' ha' hb' x = d • correspondence a b ha hb x := by
  subst a' b'
  rw [correspondence_apply, pushforwardAlong_comp b p hb hp hb',
    ← pullbackAlong_pullbackAlong a p ha hp ha', trace, map_nsmul]
  rfl

theorem correspondence_correspondence {K F F₁ F₂ Z : Type*} [Field K]
  [Field F] [Field F₁] [Field F₂] [Field Z] [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K
  Z] [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂] [HasPrincipalDivisors K Z] (φ ψ : F
  →ₐ[K] F₁) (φ' ψ' : F →ₐ[K] F₂) (u : F₁ →ₐ[K] Z) (u' : F₂ →ₐ[K] Z) (hφ : φ.toRingHom.IsIntegral)
  (hψ : ψ.toRingHom.IsIntegral) (hφ' : φ'.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral) (hu
  : u.toRingHom.IsIntegral) (hu' : u'.toRingHom.IsIntegral) (huφ' : (u'.comp
  φ').toRingHom.IsIntegral) (huψ : (u.comp ψ).toRingHom.IsIntegral) (hex : ∀ D : Divisor K F₂,
  Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D) = Divisor.pushforwardAlong u hu
  (Divisor.pullbackAlong u' hu' D)) (D : Divisor K F) : Divisor.correspondence φ ψ hφ hψ
  (Divisor.correspondence φ' ψ' hφ' hψ' D) = Divisor.correspondence (u'.comp φ') (u.comp ψ) huφ'
  huψ D := by
  let x := pullbackAlong φ' hφ' D
  exact (congrArg (pushforwardAlong ψ hψ) (hex x)).trans
    ((pushforwardAlong_pushforwardAlong ψ u hψ hu huψ (pullbackAlong u' hu' x)).trans
      (congrArg (pushforwardAlong (u.comp ψ) huψ)
        (pullbackAlong_pullbackAlong φ' u' hφ' hu' huφ' D)))

theorem correspondence_comm_of_exchange {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F')
  (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (g : F' →ₐ[K] F') (hg :
  g.toRingHom.IsIntegral) (hgs : Function.Surjective g) (h1 : g.comp φ = ψ) (h2 : g.comp ψ = φ) :
  AlgebraicCurve.Divisor.correspondence φ ψ hφ hψ = AlgebraicCurve.Divisor.correspondence ψ φ hψ hφ
  := by
  apply AddMonoidHom.ext
  intro d
  have idtrace (x : Divisor K F') :
      pushforwardAlong g hg (pullbackAlong g hg x) = (1 : ℕ) • x :=
    (pushforwardAlong_pullbackAlong_of_surjective g hg hgs x).trans (one_smul ℕ x).symm
  exact (refine_span ψ φ g φ ψ hψ hφ hg hφ hψ h2 h1 1 idtrace d).trans (one_smul ℕ _)

theorem correspondence_eq_finrankAlong_smul_correspondence_of_comp_eq
    {K F₀ E F : Type*} [Field K] [Field F₀] [Field E] [Field F]
    [Algebra K F₀] [Algebra K E] [Algebra K F] [IsCurveOver K E] [IsCurveOver K F]
    (φ₀ φ₁ : F₀ →ₐ[K] F) (hφ₀ : φ₀.toRingHom.IsIntegral) (hφ₁ : φ₁.toRingHom.IsIntegral)
    (ψ₀ ψ₁ : F₀ →ₐ[K] E) (hψ₀ : ψ₀.toRingHom.IsIntegral) (hψ₁ : ψ₁.toRingHom.IsIntegral)
    (ι : E →ₐ[K] F) (hι : ι.toRingHom.IsIntegral) (hfin : FiniteAlong K ι) (hsep : SeparableAlong K
      ι)
    (h₀ : ι.comp ψ₀ = φ₀) (h₁ : ι.comp ψ₁ = φ₁) (D : Divisor K F₀) :
    Divisor.correspondence φ₀ φ₁ hφ₀ hφ₁ D = finrankAlong K ι • Divisor.correspondence ψ₀ ψ₁ hψ₀
      hψ₁ D := by
  refine refine_span ψ₀ ψ₁ ι φ₀ φ₁ hψ₀ hψ₁ hι hφ₀ hφ₁ h₀ h₁ _ ?_ D
  intro x
  exact (pushforwardAlong_pullbackAlong_of_finite_separable ι hι hfin hsep x).trans
    (natCast_zsmul _ _)

end AlgebraicCurve.Divisor
