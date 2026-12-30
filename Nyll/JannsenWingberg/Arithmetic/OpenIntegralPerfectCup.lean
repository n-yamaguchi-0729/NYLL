/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralPerfectCupTransport
public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology

/-! # The actual integral perfect cup on the original open local subgroup -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP LocalFieldTheory
open scoped ValuativeRel

noncomputable section

universe u

attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local instance openIntegralCupAbsoluteIsTopologicalGroup :
    IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance openIntegralCupSubgroupIsTopologicalGroup
    (V : OpenSubgroup Gal(SeparableClosure K/K)) : IsTopologicalGroup V :=
  inferInstanceAs (IsTopologicalGroup V.toSubgroup)

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "R" => ZMod (n : ℕ)

variable (U : OpenSubgroup Gal(SeparableClosure K/K))

local notation "H" => ContinuousH1ZMod (p := n) (G := U)

/-- The literal fixed field of the original open subgroup supplies the local
trace and its perfect alternating cup. Its finiteness, fixing subgroup and
the descent of the given primitive root are constructed from that subgroup. -/
theorem exists_openIntegralPerfectCup (hOdd : Odd (n : ℕ))
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (n : ℕ)) (hFixed : ∀ g : U, (g : Γ) ζ = ζ) :
    let L : IntermediateField K Ω := IntermediateField.fixedField U.toSubgroup
    ∃ (hFinite : FiniteDimensional K L) (hFix : L.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K L := hFinite
      let _ : TopologicalSpace L :=
        (finiteExtensionSpectralNormedField K L).toUniformSpace.toTopologicalSpace
      let _ : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
      let _ : IsNonarchimedeanLocalField L := finiteExtensionSpectralIsNonarchimedeanLocalField K L
      let _ : CommSemiring L := (inferInstance : Field L).toSemifield.toCommSemiring
      let alg : Algebra L (SeparableClosure L) := (separableClosure L (AlgebraicClosure L)).algebra
      let _ : SMul L (SeparableClosure L) := alg.toSMul
      let f : Gal(SeparableClosure L/L) ≃ₜ* U := fixedFieldAbsoluteEquiv K U L hFix
      ∃ (ζE : L) (hζE : IsPrimitiveRoot ζE (n : ℕ)),
        (ζE : Ω) = ζ ∧
        let trE : continuousCohomologyZModPLifted (n : ℕ) Gal(SeparableClosure L/L) 2 ≃+ R :=
          integralH2TraceAtPrimitiveRoot L n (Nat.cast_ne_zero.mpr n.pos.ne') hζE
        let tr : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ R :=
          (continuousCohomologyZModPLiftedLinearEquiv (p := n) f 2).toAddEquiv.trans trE
        ∃ b : H ≃ₗ[R] (H →ₗ[R] R),
          (∀ x y, b x y = tr (continuousH1CupProductLifted (p := n) (G := U) x y)) ∧
            ∀ x, b x x = 0 := by
  intro L
  obtain ⟨hFinite, hFix, ζE, hζE, hValue⟩ :=
    openFixedField_finite_contains_primitiveRoot K U hζ hFixed
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instTopology instVal instLocal instCommSemiring instAlg instSMul f
  refine ⟨ζE, hζE, hValue, ?_⟩
  exact exists_perfectIntegralCup_of_groupEquiv L n
    (Nat.cast_ne_zero.mpr n.pos.ne') hOdd hζE f

end
end JannsenWingberg.Arithmetic
