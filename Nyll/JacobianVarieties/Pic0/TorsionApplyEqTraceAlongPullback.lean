/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion
public import Nyll.AlgebraicCurves.Divisors.Correspondences.CorrespondenceEqOrdNormDlogNormEqTraceAlongPullback
public import Nyll.JacobianVarieties.Pic0.TorsionOrdEqMul

/-!
Logarithmic differentials of torsion divisor classes carry correspondences to pullback and trace.
-/

public section

namespace AlgebraicCurve.Pic0

theorem torsion_apply_eq_traceAlong_pullbackAlong_of_correspondence
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin) (hsep : SeparableAlong K ψ)
    (hdeg : ∀ E : Divisor K F, E ∈ Divisor.degZero (K := K) (F := F) →
      Divisor.correspondence φ ψ hφ hψ E ∈ Divisor.degZero (K := K) (F := F))
    (Tbar : Pic0 K F →+ Pic0 K F)
    (hTbar : ∀ E : Divisor.degZero (K := K) (F := F),
      Tbar (Pic0.mk E) = Pic0.mk ⟨Divisor.correspondence φ ψ hφ hψ E, hdeg E E.property⟩)
    (p : ℕ) (δ : Pic0.torsion K F p →+ Ω[F⁄K])
    (hδ : ∀ (y : Pic0.torsion K F p) (E : Divisor.degZero (K := K) (F := F)) (g : F),
        Pic0.mk E = (y : Pic0 K F) → g ≠ 0 →
        (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) →
        δ y = g⁻¹ • KaehlerDifferential.D K F g)
    (x y : Pic0.torsion K F p) (hy : (y : Pic0 K F) = Tbar x) :
    δ y = Differential.traceAlong ψ (Differential.pullbackAlong φ (δ x)) := by
  obtain ⟨D, hD⟩ := Pic0.mk_surjective (x : Pic0 K F)
  obtain ⟨f, hf, orders⟩ := Pic0.torsion.exists_forall_ord_eq_mul x D hD
  have orders' (v : Place K F) : (p : ℤ) * (D : Divisor K F) v = v.ord f := (orders v).symm
  obtain ⟨g, -, hg, imageOrders, trace⟩ :=
    Divisor.correspondence_eq_ord_norm_and_dlog_norm_eq_traceAlong_pullbackAlong
      K F F' φ ψ hφ hψ hfin hN hsep p D f hf orders'
  let image : Divisor.degZero (K := K) (F := F) :=
    ⟨Divisor.correspondence φ ψ hφ hψ D, hdeg D D.property⟩
  have imageClass : Pic0.mk image = (y : Pic0 K F) :=
    (hTbar D).symm.trans ((congrArg Tbar hD).trans hy.symm)
  calc
    δ y = g⁻¹ • KaehlerDifferential.D K F g := hδ y image g imageClass hg imageOrders
    _ = Differential.traceAlong ψ
        (Differential.pullbackAlong φ (f⁻¹ • KaehlerDifferential.D K F f)) := trace
    _ = Differential.traceAlong ψ (Differential.pullbackAlong φ (δ x)) :=
      congrArg (fun ω => Differential.traceAlong ψ (Differential.pullbackAlong φ ω))
        (hδ x D f hD hf orders').symm

end AlgebraicCurve.Pic0
