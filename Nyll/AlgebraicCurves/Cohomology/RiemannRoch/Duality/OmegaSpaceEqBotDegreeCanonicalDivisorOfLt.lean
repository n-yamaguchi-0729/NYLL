module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FinrankOmegaSpaceEqEllCanonicalSub
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds

/-!
# Omega Space eq bot of degree canonical Divisor Of lt
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.OmegaSpaceBotDegreeCanonical
open AlgebraicCurve
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialtyEllSubRankOneMax

theorem _root_.AlgebraicCurve.omegaSpace_eq_bot_of_degree_canonicalDivisorOf_lt
    {K F : Type*} [Field K] [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F] [Nonempty
      (AlgebraicCurve.Place K F)]
    [FiniteDimensional K ↥(AlgebraicCurve.LSpace (0 : AlgebraicCurve.Divisor K F))]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates]
      [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    {γ : ℤ} {D₀ : AlgebraicCurve.Divisor K F} (h : AlgebraicCurve.RiemannGenusReachedAt γ D₀)
    (hWK : AlgebraicCurve.WeilKaehlerAgree K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0) (D :
      AlgebraicCurve.Divisor K F)
    [FiniteDimensional K ↥(AlgebraicCurve.omegaSpace (K := K) (F := F) D)]
    (hdeg : AlgebraicCurve.Divisor.degree (AlgebraicCurve.canonicalDivisorOf hω) <
      AlgebraicCurve.Divisor.degree D) :
    AlgebraicCurve.omegaSpace (K := K) (F := F) D = ⊥ := by
  obtain ⟨hφne, hφ, hmax⟩ := hWK hω
  have hsurj := residuePairing_surjective_of_rankOne_max
    (weilDifferentialRankOne_of_genusReached h) hφ hφne hmax D
  have hL : LSpace (canonicalDivisorOf hω - D) = ⊥ := by
    apply lSpace_eq_bot_of_degree_neg
    rw [map_sub]
    exact sub_neg.mpr hdeg
  apply (Submodule.eq_bot_iff _).mpr
  intro ψ hψ
  obtain ⟨f, hf⟩ := hsurj (⟨ψ, hψ⟩ : omegaSpace D)
  have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hL.le f.property))
  rw [hf0, map_zero] at hf
  exact congrArg Subtype.val hf.symm
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.OmegaSpaceBotDegreeCanonical
end ProofImplementation
