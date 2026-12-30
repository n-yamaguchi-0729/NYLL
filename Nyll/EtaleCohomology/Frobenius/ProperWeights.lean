/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.ConstantWeightBound
public import Nyll.EtaleCohomology.Frobenius.LevelFrobenius
public import Nyll.EtaleCohomology.Frobenius.LimitPolynomial
public import Nyll.EtaleCohomology.Duality.ClosedFiniteness
import Nyll.EtaleCohomology.Frobenius.LevelKernel
import Nyll.EtaleCohomology.Frobenius.IntegralFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckPerfect
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TorsionCompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound

/-!
# Weights for classical pullback by geometric Frobenius

On a proper scheme the identity compactification computes ordinary
cohomology. The finite comparisons intertwine the given Frobenius, hence
the Weil II characteristic polynomial annihilates classical pullback.
This yields the upper bound for a singular boundary and purity for a
smooth member of the pencil.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.Frobenius Stacks.EtaleCohomology EtaleCohomology.Classical

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
    (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fintype k]
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (hℓ : ℓ ≠ p)
    (f : X.obj ⟶ Spec (.of k)) [IsProper f] (x : GeometricPoint X.obj)

include x hℓ in
/-- The rational finite-level comparison for a polynomial annihilating
the canonical geometric Frobenius on the constant system. -/
theorem aeval_geometricFrobeniusBaseChange_eq_zero (i : ℕ) (P : Polynomial ℚ_[ℓ])
    (h : Polynomial.aeval (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f
        (CompactificationOf.ofProper f) kbar p q hcard (LAdicSheaf.constantSystem B X ℓ) i).hom
      P = 0) :
    Polynomial.aeval (rationalEllAdicCohomologyPullback ℓ
      (geometricFrobeniusBaseChange (Over.mk f) kbar p q hcard) i) P = 0 := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  let j := CompactificationOf.ofProper f
  let F : LAdicSheaf.{u, u + 1} B X ℓ := LAdicSheaf.constantSystem B X ℓ
  let T := LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F i
  let D := LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j kbar F i
    (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard)
  have : Module.Finite ℤ_[ℓ] (limit T : ModuleCat.{u + 1} ℤ_[ℓ]) :=
    finite_compactSupport_constantSystem B X ℓ kbar p q hcard hℓ f j x i
  have hf := Duality.finite_finiteLevelCohomology_of_proper ℓ
    (pullback.snd f (specAlgebraMap k kbar)) 0 i
  choose e he using exists_finiteLevel_frobenius_equiv B X ℓ f kbar p q hcard i
  exact aeval_pullback_eq_zero_of_limit _ ℓ i hf T D
    (smul_eq_zero_of_compactSupport_transition_eq_zero B X ℓ f j kbar F i) e he P h

omit [Fintype k] in
/-- Finite dimensionality after the change of scalars to an algebraic closure. -/
theorem finiteDimensional_geometricCohomology {Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]
    (d : Y ⟶ Spec (.of k)) [IsProper d] (i : ℕ) :
    FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ (fieldBaseChange (Over.mk d) kbar) i) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  exact Duality.finiteDimensional_rationalEllAdicCohomology_of_proper ℓ
    (pullback.snd d (specAlgebraMap k kbar)) i

include x hℓ in
/-- Weil II for the classical cohomology of a connected proper scheme
over a finite field. Smoothness is only used for the purity conclusion. -/
theorem proper_geometricFrobenius_weights (i : ℕ) (ι : ℚ_[ℓ] →+* ℂ) :
    letI := finiteDimensional_geometricCohomology kbar ℓ f i
    let g := geometricFrobeniusBaseChange (Over.mk f) kbar p q hcard
    let φ := rationalEllAdicCohomologyPullback ℓ g i
    IsCharpolyMixedOfWeightLE (p ^ q) ι i φ ∧
      (Smooth f → IsCharpolyPureOfWeight (p ^ q) ι i φ) := by
  let j := CompactificationOf.ofProper f
  let F : LAdicSheaf.{u, u + 1} B X ℓ := LAdicSheaf.constantSystem B X ℓ
  have := finiteDimensional_geometricCohomology kbar ℓ f i
  have hfd := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    B ℓ kbar p q hcard hℓ X f j
  have : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := hfd F i
  let φ := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
    p q hcard F i).hom
  have ha := aeval_geometricFrobeniusBaseChange_eq_zero B X ℓ kbar p q hcard hℓ f x i
    φ.charpoly φ.aeval_self_charpoly
  obtain ⟨hm, hp⟩ := constantSystem_weightBound B X ℓ kbar p q hcard hℓ f j x i ι
  exact ⟨fun z hz => hm z (isRoot_map_of_aeval_zero ι _ _ ha hz),
    fun hs z hz => hp inferInstance hs z (isRoot_map_of_aeval_zero ι _ _ ha hz)⟩

end EtaleCohomology
