/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.TrivialSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckPerfect
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TorsionCompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupportFunctoriality

/-!
# Integral finite generation for a lisse lattice

Apply the integral part of Tag 03V4 to the actual perfect tower of
a representation. In particular a single exponent bounds torsion
in the constant system before passing to rational coefficients.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Matrix
open Stacks.EtaleCohomology Stacks.InverseSystem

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

include hcard hℓ

/-- Compactly supported integral cohomology of the lattice used in
the representation-sheaf construction is finite over the adic integers. -/
theorem finite_compactSupport_representationSheaf {r : ℕ}
    (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ) (i : ℤ) :
    Module.Finite ℤ_[ℓ] (LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) i) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let F := LAdicSheaf.representationSheaf B X x ρ hρ
  have hF := powExact_etaleLevel_representationLAdicSheaf B X x (integralModel ρ hρ)
    (continuous_integralModel ρ hρ)
  have hP := isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
    B X ℓ x (integralModel ρ hρ) (continuous_integralModel ρ hρ) f j kbar p q hcard hℓ
  exact finite_limit_of_iso _ i
    (LAdicSheaf.geometricLevelCohomologySystemIso B X ℓ f j kbar p q hcard F hF hP i)

include x in
/-- Finite generation of the geometric cohomology of the constant system,
also on singular varieties. -/
theorem finite_compactSupport_constantSystem (i : ℤ) :
    Module.Finite ℤ_[ℓ] (LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.constantSystem B X ℓ) i) := by
  let ρ : EtaleFundamentalGroup X.obj x →* GL (Fin 1) ℚ_[ℓ] := 1
  have hρ : Continuous ρ := continuous_const
  have := finite_compactSupport_representationSheaf B X ℓ kbar p q hcard hℓ f j x ρ hρ i
  obtain ⟨e⟩ := nonempty_trivial_representationSheaf_iso B X ℓ x hρ
  apply Module.Finite.of_surjective
    (LAdicSheaf.geometricCompactlySupportedCohomologyMap f j kbar e.hom i).hom
  intro y
  refine ⟨LAdicSheaf.geometricCompactlySupportedCohomologyMap f j kbar e.inv i y, ?_⟩
  have he := LAdicSheaf.geometricCompactlySupportedCohomologyMap_comp f j kbar e.inv e.hom i
  rw [e.inv_hom_id, LAdicSheaf.geometricCompactlySupportedCohomologyMap_id] at he
  exact ConcreteCategory.congr_hom he.symm y

end EtaleCohomology
