/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace
public import Nyll.AlgebraicCurves.Differentials.Trace.TraceDiffInvSmulDEqInvNormSmulDNorm
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Differentials.Trace.DifferentialTraceAlongEqTraceDiff
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion

/-! # Orders and logarithmic differentials of the same norm -/

@[expose] public section

open AlgebraicCurve KaehlerDifferential

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
namespace AlgebraicCurve.DlogCorrespondence

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem mul_pullbackAlong_eq_ord [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) {n : ℤ} {D : Divisor K F} {f : F}
    (hD : ∀ v : Place K F, n * D v = v.ord f) (w : Place K F') :
    n * Divisor.pullbackAlong φ hφ D w = w.ord (φ f) :=
  (Divisor.ord_algebraMap_eq_mul_pullbackAlong φ hφ (m := n) (f := f) (D := D)
    (fun v => (hD v).symm) w).symm

theorem mul_pushforwardAlong_eq_ord (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin) {n : ℤ} {E : Divisor K F'} {g : F'}
    (hg : g ≠ 0) (hE : ∀ w : Place K F', n * E w = w.ord g) (v : Place K F) :
    n * Divisor.pushforwardAlong ψ hψ E v =
      v.ord (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F g) :=
  (Divisor.ord_norm_eq_mul_pushforwardAlong ψ hψ hfin hN (m := n) (D := E)
    hg (fun w => (hE w).symm) v).symm

theorem norm_along_ne_zero (ψ : F →ₐ[K] F') (hfin : FiniteAlong K ψ) {g : F'} (hg : g ≠ 0) :
    (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F g) ≠ 0 := by
  let : Algebra F F' := algebraAlong ψ
  have : FiniteDimensional F F' := hfin
  rwa [Algebra.norm_ne_zero_iff]

theorem mul_correspondence_eq_ord [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin) {n : ℤ} {D : Divisor K F} {f : F}
    (hf : f ≠ 0) (hD : ∀ v : Place K F, n * D v = v.ord f) (v : Place K F) :
    n * Divisor.correspondence φ ψ hφ hψ D v =
      v.ord (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f)) := by
  exact mul_pushforwardAlong_eq_ord ψ hψ hfin hN (n := n)
    (E := Divisor.pullbackAlong φ hφ D) ((map_ne_zero φ).mpr hf)
    (mul_pullbackAlong_eq_ord φ hφ hD) v

theorem pullbackAlong_dlog (φ : F →ₐ[K] F') (f : F) :
    Differential.pullbackAlong φ (f⁻¹ • D K F f) = (φ f)⁻¹ • D K F' (φ f) := by
  simp only [Differential.pullbackAlong_smul, map_inv₀, Differential.pullbackAlong_D]

theorem traceAlong_apply_eq_traceDiff (ψ : F →ₐ[K] F') (hsep : SeparableAlong K ψ)
    (ω' : Ω[F'⁄K]) :
    Differential.traceAlong ψ ω' =
      (let _ : Algebra F F' := algebraAlong ψ
       have _ : IsScalarTower K F F' :=
        isScalarTower_along ψ
       traceDiff K F F' ω') :=
  Differential.traceAlong_eq_traceDiff K F F' ψ hsep ω'

theorem traceAlong_dlog (ψ : F →ₐ[K] F') (hsep : SeparableAlong K ψ) (g : F') :
    Differential.traceAlong ψ (g⁻¹ • D K F' g) =
      (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F g)⁻¹ •
        D K F (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F g) := by
  let : Algebra F F' := algebraAlong ψ
  have := isScalarTower_along ψ
  have : Algebra.IsSeparable F F' := hsep
  exact (Differential.traceAlong_eq_traceDiff K F F' ψ hsep _).trans
    (traceDiff_inv_smul_D_eq_inv_norm_smul_D_norm K F F' g)

theorem traceAlong_pullbackAlong_dlog (φ ψ : F →ₐ[K] F') (hsep : SeparableAlong K ψ) (f : F) :
    Differential.traceAlong ψ (Differential.pullbackAlong φ (f⁻¹ • D K F f)) =
      (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f))⁻¹ •
        D K F (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f)) :=
  (congrArg (Differential.traceAlong ψ) (pullbackAlong_dlog φ f)).trans
    (traceAlong_dlog ψ hsep (φ f))

theorem differentialCorrespondence_dlog (φ ψ : F →ₐ[K] F') (hsep : SeparableAlong K ψ) (f : F) :
    Differential.correspondence ψ φ (f⁻¹ • D K F f) =
      (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f))⁻¹ •
        D K F (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f)) :=
  traceAlong_pullbackAlong_dlog φ ψ hsep f

theorem correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
    [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin) (hsep : SeparableAlong K ψ)
    (n : ℤ) (D : Divisor K F) (f : F) (hf : f ≠ 0)
    (hD : ∀ v : Place K F, n * D v = v.ord f) :
    ∃ g : F, g = (let _ : Algebra F F' := algebraAlong ψ; Algebra.norm F (φ f)) ∧ g ≠ 0 ∧
      (∀ v : Place K F, n * Divisor.correspondence φ ψ hφ hψ D v = v.ord g) ∧
      g⁻¹ • KaehlerDifferential.D K F g =
        Differential.traceAlong ψ
          (Differential.pullbackAlong φ (f⁻¹ • KaehlerDifferential.D K F f)) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · exact norm_along_ne_zero ψ hfin ((map_ne_zero_iff φ φ.injective).mpr hf)
  · exact mul_correspondence_eq_ord φ ψ hφ hψ hfin hN hf hD
  · exact (differentialCorrespondence_dlog φ ψ hsep f).symm

theorem exists_rep_of_mem_torsion {p : ℕ} {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F p) :
    ∃ (D : Divisor.degZero (K := K) (F := F)) (f : F), Pic0.mk D = x ∧ f ≠ 0 ∧
      ∀ v : Place K F, (p : ℤ) * (D : Divisor K F) v = v.ord f := by
  obtain ⟨d, u, rep, nz, _, values⟩ := Pic0.exists_mk_eq_and_dvd_ord_of_mem_torsion hx
  exact ⟨d, u, rep, nz, fun v => (values v).symm⟩

theorem correspondence_mem_torsion [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) (p : ℕ) {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F p) :
    Pic0.correspondence φ ψ hφ hψ hFI hfin hN x ∈ Pic0.torsion K F p := by
  let T := Pic0.correspondence φ ψ hφ hψ hFI hfin hN
  exact Pic0.mem_torsion.mpr ((map_zsmul T (p : ℤ) x).symm.trans
    ((congrArg T (Pic0.mem_torsion.mp hx)).trans (map_zero T)))

theorem dlogMap_torsion_correspondence [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) (hsep : SeparableAlong K ψ) (p : ℕ)
    (δ : Pic0.torsion K F p → Ω[F⁄K])
    (hδ : ∀ (x : Pic0.torsion K F p) (E : Divisor.degZero (K := K) (F := F)) (g : F),
      Pic0.mk E = (x : Pic0 K F) → g ≠ 0 →
      (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) → δ x = g⁻¹ • D K F g)
    (x y : Pic0.torsion K F p)
    (hxy : (y : Pic0 K F) = Pic0.correspondence φ ψ hφ hψ hFI hfin hN x) :
    δ y = Differential.traceAlong ψ (Differential.pullbackAlong φ (δ x)) := by
  obtain ⟨d, u, rep, nz, values⟩ := exists_rep_of_mem_torsion x.property
  let e := Pic0.degZeroCorrespondence φ ψ hφ hψ hFI d
  have target : Pic0.mk e = (y : Pic0 K F) := by
    rw [hxy, ← rep, Pic0.correspondence_mk]
  let : Algebra F F' := algebraAlong ψ
  let z := Algebra.norm F (φ u)
  have hz : z ≠ 0 := norm_along_ne_zero ψ hfin ((map_ne_zero φ).mpr nz)
  have translated (v : Place K F) : (p : ℤ) * (e : Divisor K F) v = v.ord z :=
    mul_correspondence_eq_ord φ ψ hφ hψ hfin hN nz values v
  rw [hδ y e z target hz translated, hδ x d u rep nz values]
  exact (traceAlong_pullbackAlong_dlog φ ψ hsep u).symm

theorem dlogMap_correspondence [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) (hsep : SeparableAlong K ψ) (p : ℕ)
    (δ : Pic0 K F → Ω[F⁄K])
    (hδ : ∀ (x : Pic0 K F) (E : Divisor.degZero (K := K) (F := F)) (g : F), Pic0.mk E = x →
      g ≠ 0 → (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) → δ x = g⁻¹ • D K F g)
    {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F p) :
    δ (Pic0.correspondence φ ψ hφ hψ hFI hfin hN x) =
      Differential.traceAlong ψ (Differential.pullbackAlong φ (δ x)) := by
  let a : Pic0.torsion K F p := ⟨x, hx⟩
  let b : Pic0.torsion K F p :=
    ⟨_, correspondence_mem_torsion φ ψ hφ hψ hFI hfin hN p hx⟩
  exact dlogMap_torsion_correspondence φ ψ hφ hψ hFI hfin hN hsep p
    (fun t => δ t.val) (fun t => hδ t.val) a b rfl

theorem dlogMap_correspondence' [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) (hsep : SeparableAlong K ψ) (p : ℕ)
    (δ : Pic0 K F → Ω[F⁄K])
    (hδ : ∀ (x : Pic0 K F) (E : Divisor.degZero (K := K) (F := F)) (g : F), Pic0.mk E = x →
      g ≠ 0 → (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) → δ x = g⁻¹ • D K F g)
    {x : Pic0 K F} (hx : x ∈ Pic0.torsion K F p) :
    δ (Pic0.correspondence φ ψ hφ hψ hFI hfin hN x) = Differential.correspondence ψ φ (δ x) :=
  dlogMap_correspondence φ ψ hφ hψ hFI hfin hN hsep p δ hδ hx

end AlgebraicCurve.DlogCorrespondence
end Divisor_correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
end AlgebraicCurves.Divisors.Proofs

open AlgebraicCurves.Divisors.Proofs
open Divisor_correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
open AlgebraicCurve.DlogCorrespondence
  renaming correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong → normComparison in
theorem
  _root_.AlgebraicCurve.Divisor.correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
    (K F F' : Type*) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [AlgebraicCurve.HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong K ψ) (hN : AlgebraicCurve.NormFormulaAlong K ψ hfin)
    (hsep : AlgebraicCurve.SeparableAlong K ψ)
    (n : ℤ) (D : AlgebraicCurve.Divisor K F) (f : F) (hf : f ≠ 0)
    (hD : ∀ v : AlgebraicCurve.Place K F, n * D v = v.ord f) :
    ∃ g : F, g = (let _ : Algebra F F' :=
      AlgebraicCurve.algebraAlong ψ; Algebra.norm F (φ f)) ∧ g ≠ 0 ∧
      (∀ v : AlgebraicCurve.Place K F,
        n * AlgebraicCurve.Divisor.correspondence φ ψ hφ hψ D v = v.ord g) ∧
      g⁻¹ • KaehlerDifferential.D K F g =
        AlgebraicCurve.Differential.traceAlong ψ
          (AlgebraicCurve.Differential.pullbackAlong φ (f⁻¹ • KaehlerDifferential.D K F f)) :=
  normComparison
    φ ψ hφ hψ hfin hN hsep n D f hf hD
