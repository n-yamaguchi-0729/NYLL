/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Chains of primes at a point of an affine open -/

public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- Contraction to the affine chart preserves strict inclusions of primes. -/
theorem IsAffineOpen.ringKrullDim_stalk_le
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim Γ(X, U) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (X.presheaf.germ U x hx).hom) ?_
  exact Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
    (PrimeSpectrum.localization_comap_injective (X.presheaf.stalk x) p.primeCompl)

end AlgebraicGeometry
