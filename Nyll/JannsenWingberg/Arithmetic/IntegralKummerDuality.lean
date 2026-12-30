/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralCharacterEquiv
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterPairing
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv
public import Nyll.GaloisCohomology.Topology.ContinuousCupLow

/-! # The actual Kummer functional at an arbitrary positive exponent -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local notation "q" => (n : ℕ)
local notation "Γ" => Gal(SeparableClosure K/K)
local notation "Z" => trivialIntegralZModPLifted q Γ
local notation "Mu" => separableMuTopRep K q
local notation "D" => discreteLinearDual Z Mu
local notation "κ" => ContinuousCohomology.map (ContinuousMonoidHom.id Γ)

local instance integralFunctionalTrivialDiscrete : DiscreteTopology Z :=
  inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod q)))

private theorem integralKummerFunctional_localTate (hn : (q : K) ≠ 0)
    (x : continuousCohomology 1 Z) (y : continuousCohomology 1 D) :
    primeCharacterKummerPairing K n hn x (κ (primeCharacterDualIso K q).hom 1 y) =
      localTatePairingOne K n Z hn x y := by
  let f := primeCharacterDualIso K q
  have h := map_cupOneOne (discreteLinearDualIntEvaluation Z Mu)
    (discreteLinearDualIntEvaluation_continuous Z Mu)
    (discreteLinearDualIntEvaluation_equivariant Z Mu)
    (ContinuousMonoidHom.id Γ) (𝟙 Z) f.hom (𝟙 Mu)
    (kummerScalarPairing K q) (kummerScalarPairing_continuous K q)
    (kummerScalarPairing_equivariant K q)
    (fun a b => (kummerScalarPairing_primeCharacterDual K q a b).symm) x y
  simp only [ContinuousCohomology.map_id, ConcreteCategory.id_apply] at h
  exact congrArg (localKummerTrace K n hn) h.symm

/-- Every additive functional on the actual Kummer H1 is represented by a
unique original continuous Z/n character. No primitive root in K is assumed. -/
theorem existsUnique_integralCharacterKummerFunctional (hn : (q : K) ≠ 0)
    (l : continuousCohomology 1 Mu →+ ZMod q) :
    ∃! c : ContinuousH1ZMod (p := q) (G := Γ),
      ∀ y : continuousCohomology 1 Mu,
        primeCharacterKummerPairing K n hn (integralCharacterClass c) y = l y := by
  let : NeZero q := ⟨n.pos.ne'⟩
  let : Finite Z := inferInstanceAs (Finite (ULift.{u} (ZMod q)))
  have hAction : Continuous (fun ga : Γ × Z => (Z).ρ ga.1 ga.2) := continuous_snd
  have hAn (a : Z) : q • a = 0 := by
    apply ULift.ext
    change q • (show ULift.{u} (ZMod q) from a).down = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hTate := (localTatePairingAdjoints_bijective K n Z hn hAction hAn).2.1
  let F : TopRep.{u} ℤ Γ ⥤ TopModuleCat.{u} ℤ :=
    homogeneousContinuousCochainsFunctorOver ℤ Γ ⋙
      HomologicalComplex.homologyFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) 1
  let f : D ≅ Mu := primeCharacterDualIso K q
  let mf := F.map f.hom
  have hmf : Function.Bijective mf := map_bijective_of_coeffIso f 1
  let lD := l.comp mf.hom.toLinearMap.toAddMonoidHom
  obtain ⟨x, hx⟩ := hTate.2 lD
  obtain ⟨c, hc⟩ := (integralCharacterClass_bijective q Γ).2 x
  have hNorm (y : continuousCohomology 1 Mu) :
      primeCharacterKummerPairing K n hn (integralCharacterClass c) y = l y := by
    obtain ⟨z, rfl⟩ := hmf.2 y
    rw [hc]
    have h := integralKummerFunctional_localTate K n hn x z
    exact h.trans (DFunLike.congr_fun hx z)
  refine ⟨c, hNorm, fun d hd => ?_⟩
  apply (integralCharacterClass_bijective q Γ).1
  apply hTate.1
  apply AddMonoidHom.ext
  intro z
  change localTatePairingOne K n Z hn (integralCharacterClass d) z =
    localTatePairingOne K n Z hn (integralCharacterClass c) z
  rw [← integralKummerFunctional_localTate, ← integralKummerFunctional_localTate]
  exact (hd (mf z)).trans (hNorm (mf z)).symm

end
end JannsenWingberg.Arithmetic
