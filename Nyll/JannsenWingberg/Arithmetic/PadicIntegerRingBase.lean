/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.Padic.PrincipalUnits
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # The original valuation integer ring as an integral p-adic integer algebra -/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open scoped ValuativeRel

universe u

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
  [ValuativeRel K]
  [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]

/-- The p-adic integers act on the original integer ring through the
original extension of valuative relations. -/
@[instance_reducible]
noncomputable def padicIntegerRingAlgebra : Algebra ℤ_[p] 𝒪[K] :=
  ((algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp
    (LocalFieldTheory.Padic.integerRingEquivPadicInt p).symm.toRingHom).toAlgebra

/-- This integer-ring algebra preserves the given map of the ambient fields. -/
theorem padicIntegerRingAlgebra_coe (z : ℤ_[p]) :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    ((algebraMap ℤ_[p] 𝒪[K] z : 𝒪[K]) : K) =
      algebraMap ℚ_[p] K (z : ℚ_[p]) := by
  intro instAlgebra
  rfl

/-- A finite local extension has an integer ring integral over `ℤ_p`,
using its original valuation and the same explicitly constructed algebra. -/
theorem padicIntegerRingAlgebra_isIntegral
    [FiniteDimensional ℚ_[p] K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    Algebra.IsIntegral ℤ_[p] 𝒪[K] := by
  intro instAlgebra
  let : IsIntegralClosure 𝒪[K] 𝒪[ℚ_[p]] K :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure ℚ_[p] K
  have hIntegral : Algebra.IsIntegral 𝒪[ℚ_[p]] 𝒪[K] :=
    IsIntegralClosure.isIntegral_algebra 𝒪[ℚ_[p]] K
  let e : 𝒪[ℚ_[p]] ≃+* ℤ_[p] :=
    LocalFieldTheory.Padic.integerRingEquivPadicInt p
  have hMap : (algebraMap ℤ_[p] 𝒪[K]).comp e.toRingHom =
      algebraMap 𝒪[ℚ_[p]] 𝒪[K] := by
    apply RingHom.ext
    intro z
    change algebraMap 𝒪[ℚ_[p]] 𝒪[K] (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  exact ⟨fun z => (e.isIntegral_iff hMap z).mp (hIntegral.isIntegral z)⟩

/-- The same integer algebra is compatible with every given common
ambient field tower. -/
theorem padicIntegerRingAlgebra_isScalarTower
    (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra K Ω]
    [IsScalarTower ℚ_[p] K Ω] [Algebra ℤ_[p] Ω]
    [IsScalarTower ℤ_[p] ℚ_[p] Ω] :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    IsScalarTower ℤ_[p] 𝒪[K] Ω := by
  intro instAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro z
  change algebraMap ℤ_[p] Ω z =
    algebraMap K Ω (((algebraMap ℤ_[p] 𝒪[K] z : 𝒪[K]) : K))
  rw [padicIntegerRingAlgebra_coe,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω,
    IsScalarTower.algebraMap_apply ℚ_[p] K Ω, PadicInt.algebraMap_apply]

/-- The residue field of the original extended valuation has characteristic `p`. -/
theorem padicIntegerRing_residueCharP :
    CharP (IsLocalRing.ResidueField 𝒪[K]) p := by
  let e : IsLocalRing.ResidueField 𝒪[ℚ_[p]] ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv
      (LocalFieldTheory.Padic.integerRingEquivPadicInt p)).trans
        (PadicInt.residueField (p := p))
  have : CharP (IsLocalRing.ResidueField 𝒪[ℚ_[p]]) p :=
    e.toRingHom.charP e.injective p
  let f : IsLocalRing.ResidueField 𝒪[ℚ_[p]] →+*
      IsLocalRing.ResidueField 𝒪[K] :=
    IsLocalRing.ResidueField.map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])
  exact charP_of_injective_ringHom f.injective p

end JannsenWingberg
