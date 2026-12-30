/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Prime Spectrum range comap eq zero Locus ker of is Integral
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace PrimeSpectrum_range_comap_eq_zeroLocus_ker_of_isIntegral

universe u v

open PrimeSpectrum

theorem _root_.PrimeSpectrum.range_comap_eq_zeroLocus_ker_of_isIntegral
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral) :
    Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.zeroLocus (RingHom.ker f) := by
  rw [← (PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf).isClosed_range.closure_eq,
    PrimeSpectrum.closure_range_comap]

end PrimeSpectrum_range_comap_eq_zeroLocus_ker_of_isIntegral
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
