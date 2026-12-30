/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Pic0.Transport
public import Nyll.AlgebraicCurves.Divisors.Maps.MapComposition
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PullbackAlongSmul

/-! # Transport along an isomorphism of function fields -/

public section

namespace AlgebraicCurve.Pic0

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [HasPrincipalDivisors K L]

/-- The identity pullback is an injective idempotent. -/
private theorem pullIdentity (h : (AlgHom.id K L).toRingHom.IsIntegral) (D : Divisor K L) :
    Divisor.pullbackAlong (AlgHom.id K L) h D = D := by
  let f := AlgHom.id K L
  have cancel : Function.LeftInverse (Divisor.pushforwardAlong f h)
      (Divisor.pullbackAlong f h) :=
    Divisor.pushforwardAlong_pullbackAlong_of_surjective f h (fun x => ⟨x, rfl⟩)
  exact cancel.injective (Divisor.pullbackAlong_pullbackAlong f f h h h D)

private theorem pullSurj [HasPrincipalDivisors K F] (f : F →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (h : FundamentalIdentityAlong K f hf)
    (inv : L →ₐ[K] F) (hi : Function.RightInverse inv f)
    (hinv : inv.toRingHom.IsIntegral) : Function.Surjective (pullbackAlongHom f hf h) := by
  have right (D : Divisor K L) :
      Divisor.pullbackAlong f hf (Divisor.pullbackAlong inv hinv D) = D := by
    have hc : f.comp inv = AlgHom.id K L := AlgHom.ext hi
    have integral : (f.comp inv).toRingHom.IsIntegral :=
      RingHom.isIntegral_of_surjective _ (fun x => ⟨x, hi x⟩)
    rw [Divisor.pullbackAlong_pullbackAlong inv f hinv hf integral]
    revert integral
    rw [hc]
    exact fun hi => pullIdentity hi D
  intro x
  obtain ⟨D, rfl⟩ := mk_surjective x
  have push : Divisor.pushforwardAlong f hf (D : Divisor K L) =
      Divisor.pullbackAlong inv hinv (D : Divisor K L) :=
    (congrArg (Divisor.pushforwardAlong f hf) (right D).symm).trans
      (Divisor.pushforwardAlong_pullbackAlong_of_surjective f hf hi.surjective _)
  refine ⟨mk (pushforwardAlongDegZero f hf D), ?_⟩
  rw [pullbackAlongHom_mk]
  refine congrArg mk (Subtype.ext ?_)
  exact (congrArg (Divisor.pullbackAlong f hf) push).trans (right D)

theorem roof_package_of_surjective
    {K F₀ F₁ F₂ : Type} [Field K] [CharZero K] [Field F₀] [Field F₁] [Field F₂]
    [Algebra K F₀] [Algebra K F₁] [Algebra K F₂]
    [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂]
    (ι : F₁ →ₐ[K] F₂) (hι : ι.toRingHom.IsIntegral) (hFI : FundamentalIdentityAlong K ι hι)
    (hιs : Function.Surjective ι)
    (α : F₀ →ₐ[K] F₁) (hα : α.toRingHom.IsIntegral) (hια : (ι.comp α).toRingHom.IsIntegral)
    (W : F₁ ≃ₐ[K] F₁) :
    (∀ D : Divisor K F₁, Divisor.pushforwardAlong ι hι (Divisor.pullbackAlong ι hι D) = D) ∧
    Function.Surjective (Pic0.pullbackAlongHom ι hι hFI) ∧
    (∀ D : Divisor K F₁,
      Divisor.pushforwardAlong (ι.comp α) hια (Divisor.pullbackAlong ι hι D) =
        Divisor.pushforwardAlong α hα D) ∧
    ∃ θ : F₂ ≃ₐ[K] F₂, (∀ a : F₁, θ (ι a) = ι (W.symm a)) ∧
      ∀ x₁ : Pic0 K F₁,
        SemilinearAut.ofAlgAut θ • Pic0.pullbackAlongHom ι hι hFI x₁ =
          Pic0.pullbackAlongHom ι hι hFI (SemilinearAut.ofAlgAut W.symm • x₁) := by
  let e := AlgEquiv.ofBijective ι ⟨ι.toRingHom.injective, hιs⟩
  let θ := e.symm.trans (W.symm.trans e)
  have commute (x : F₁) : θ (ι x) = ι (W.symm x) :=
    congrArg (fun z => e (W.symm z)) (e.symm_apply_apply x)
  have square : SemilinearAut.IntertwinesAlong ι.toRingHom
      (SemilinearAut.ofAlgAut W.symm) (SemilinearAut.ofAlgAut θ) := commute
  have cancel := Divisor.pushforwardAlong_pullbackAlong_of_surjective ι hι hιs
  refine ⟨cancel, pullSurj ι hι hFI e.symm.toAlgHom e.apply_symm_apply
    (RingHom.isIntegral_of_surjective _ e.symm.surjective), ?_, θ, commute, ?_⟩
  · intro D
    exact (Divisor.pushforwardAlong_comp α ι hα hι hια _).trans
      (congrArg (Divisor.pushforwardAlong α hα) (cancel D))
  · intro x
    obtain ⟨D, rfl⟩ := mk_surjective x
    rw [pullbackAlongHom_mk, SemilinearAut.pic0_smul_mk, SemilinearAut.pic0_smul_mk,
      pullbackAlongHom_mk]
    exact congrArg mk (Subtype.ext (SemilinearAut.pullbackAlong_smul ι hι square D).symm)

end AlgebraicCurve.Pic0
