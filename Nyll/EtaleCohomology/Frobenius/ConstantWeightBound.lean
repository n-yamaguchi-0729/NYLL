/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusPoincarePairing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.EigenvalueAlgebraicity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRestrictionIsogeny
public import Nyll.EtaleCohomology.Frobenius.TrivialSheaf
import Nyll.EtaleCohomology.Frobenius.ConstantCompanions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckPerfect
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TorsionCompactSupportFiniteness

/-!
# Weil II for the constant rank-one system

Apply Tag 03VH to the trivial representation and transport the result to
the constant system. The companions and the identifications of the
coefficient sheaves are constructed in this library.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Matrix
open Stacks.EtaleCohomology

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
    (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fintype k]
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (hℓ : ℓ ≠ p)
    (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (x : GeometricPoint X.obj)

include x hℓ

/-- Compactly supported weight bound for the constant system. The upper
bound is an equality in the smooth proper case. -/
theorem constantSystem_weightBound (i : ℤ) (ι : ℚ_[ℓ] →+* ℂ) :
    let F := LAdicSheaf.constantSystem B X ℓ
    haveI := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology B ℓ
      kbar p q hcard hℓ X f j F i
    let φ := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
      p q hcard F i).hom
    IsCharpolyMixedOfWeightLE (p ^ q) ι i φ ∧
      (IsProper f → Smooth f → IsCharpolyPureOfWeight (p ^ q) ι i φ) := by
  let ρ : EtaleFundamentalGroup X.obj x →* GL (Fin 1) ℚ_[ℓ] := 1
  have hρ : Continuous ρ := continuous_const
  let F : LAdicSheaf.{u, u + 1} B X ℓ := LAdicSheaf.constantSystem B X ℓ
  let G : LAdicSheaf.{u, u + 1} B X ℓ := LAdicSheaf.representationSheaf B X x ρ hρ
  have hfd := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    B ℓ kbar p q hcard hℓ X f j
  have hF : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := hfd F i
  have hG : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G i) := hfd G i
  obtain ⟨e⟩ := nonempty_trivial_representationSheaf_iso B X ℓ x hρ
  have he := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_isogeny
    B X ℓ f j kbar p q hcard
    (F := G) (G := F) e.hom e.inv 0
    (by rw [pow_zero, one_smul, e.hom_inv_id])
    (by rw [pow_zero, one_smul, e.inv_hom_id]) i
  obtain ⟨hm, hp⟩ := LAdicSheaf.weightBound B ℓ kbar p q hcard hℓ X f j x ρ hρ
    (fun τ => hasDeligneConclusions_trivial (geometricFrobeniusFamily f x) p 1 τ)
  dsimp only
  constructor
  · intro z hz
    apply hm i ι z
    exact he ▸ hz
  · intro hproper hsmooth z hz
    apply hp hproper hsmooth i ι z
    exact he ▸ hz

end EtaleCohomology
