/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.SerrePairing
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity

public import Nyll.AlgebraicCurves.Cohomology.SerrePairingPullbackEqSerrePairingTraceAlong
import Mathlib.RingTheory.Flat.Basic

/-! # Trace of a differential against a pulled-back class -/

public section

open TensorProduct AlgebraicCurve

namespace AlgebraicCurves.Cohomology.Proofs.SerrePairingTracePullback.AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem exists_eq_smul_pullbackAlong [IsCurveOver K F'] (φ : F →ₐ[K] F') (hsep : SeparableAlong K φ)
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (ω' : Ω[F'⁄K]) :
    ∃ u : F', ω' = u • Differential.pullbackAlong φ ω₀ := by
  let : Algebra F F' := algebraAlong φ
  have := isScalarTower_along φ
  have : Algebra.IsSeparable F F' := hsep
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  have inj := Module.Flat.rTensor_preserves_injective_linearMap (M := Ω[F⁄K])
    (Algebra.linearMap F F') (algebraMap F F').injective
  have nz : Differential.pullbackAlong φ ω₀ ≠ 0 := by
    intro zero
    have base : (1 : F) ⊗ₜ[F] ω₀ = 0 := by
      apply inj
      apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F F').injective
      rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, map_zero, map_zero,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact zero
    apply hω₀
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid F Ω[F⁄K]) base
  have spans : Submodule.span F' {Differential.pullbackAlong φ ω₀} = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero _ nz).mp IsCurveOver.finrank_kaehler
  have member : ω' ∈ Submodule.span F' {Differential.pullbackAlong φ ω₀} := by
    rw [spans]
    exact Submodule.mem_top
  exact (Submodule.mem_span_singleton.mp member).elim fun a e => ⟨a, e.symm⟩

end AlgebraicCurves.Cohomology.Proofs.SerrePairingTracePullback.AlgebraicCurve

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open AlgebraicCurves.Cohomology.Proofs.SerrePairingTracePullback.AlgebraicCurve

theorem residueSumOffChart_smul [HasCanonicalLocalResidueKStar K F]
    [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (S : Set (Place K F)) (u : F) (ω : Ω[F⁄K]) (x : F) :
    residueSumOffChart S (u • ω) x = residueSumOffChart S ω (u * x) := by
  classical
  refine finsum_congr fun v => ?_
  rw [kaehlerResidueTerm_extendOffChart, kaehlerResidueTerm_extendOffChart,
    kaehlerResidueTerm_smul_diagonal]

theorem serrePairing_traceAlong_eq_serrePairing_pullbackAlong
    {K : Type*} {F : Type*} {F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K F', w.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] [IsCurveOver K F']
    [HasCanonicalDivisor (K := K) (F := F)] [HasCanonicalDivisor (K := K) (F := F')]
    [HasPrincipalDivisors K F]
    (hRT : ResidueTheorem K F) (hRT' : ResidueTheorem K F')
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hsep : SeparableAlong K φ)
    (hfib : FibreResidueIdentityAlong φ hφ)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (ω' : ↥(regularDifferentials K F'))
    (hω : Differential.traceAlong φ (ω' : Ω[F'⁄K]) ∈ regularDifferentials K F)
    (x : cechH1 S₀ S₁ (0 : Divisor K F)) :
    serrePairing hRT hcover ⟨Differential.traceAlong φ (ω' : Ω[F'⁄K]), hω⟩ x
      = serrePairing hRT' (preimage_restrictAlong_union_eq_univ φ hφ hcover) ω'
          (cechH1.pullbackAlong φ hφ S₀ S₁ x) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨η, nz⟩ := exists_ne (0 : Ω[F⁄K])
  obtain ⟨c, factor⟩ := exists_eq_smul_pullbackAlong φ hsep nz ω'.val
  have scalar : traceFunAlong φ (c * φ f.val) = traceFunAlong φ c * f.val := by
    let : Algebra F F' := algebraAlong φ
    change Algebra.trace F F' (c * algebraMap F F' f.val) = Algebra.trace F F' c * f.val
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  change residueSumOffChart S₀ (Differential.traceAlong φ ω'.val) f.val =
    residueSumOffChart (Place.restrictAlong φ hφ ⁻¹' S₀) ω'.val (φ f.val)
  have tr : Differential.traceAlong φ ω'.val = traceFunAlong φ c • η :=
    (congrArg (Differential.traceAlong φ) factor).trans
      (Differential.traceAlong_smul_pullbackAlong φ hsep c η)
  rw [tr, factor, residueSumOffChart_smul, residueSumOffChart_smul, hfib.offChart, scalar]

end AlgebraicCurve
