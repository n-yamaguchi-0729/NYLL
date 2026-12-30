/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralCupTrace
public import Nyll.JannsenWingberg.Arithmetic.IntegralCharacterEquiv
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterPairing
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv
public import Nyll.GaloisCohomology.Topology.ContinuousCupLow

/-! # Perfectness of the actual integral character cup at the specified root -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local notation "q" => (n : ℕ)
local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := q) (G := Γ)
local notation "Z" => trivialIntegralZModPLifted q Γ
local notation "Mu" => separableMuTopRep K q
local notation "D" => discreteLinearDual Z Mu
local notation "κ" => ContinuousCohomology.map (ContinuousMonoidHom.id Γ)

local instance integralTrivialDiscrete : DiscreteTopology Z :=
  inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod q)))

private theorem integralKummerPairing_eq_localTate (hn : (q : K) ≠ 0)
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

/-- The actual cup, with the trace from the specified primitive root, gives
an isomorphism to the full Z/n-linear dual. This uses the actual local Tate
pairing and does not require n to be prime or a field-valued dual. -/
theorem exists_perfectIntegralCharacterCup (hn : (q : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    ∃ b : H ≃ₗ[ZMod q] (H →ₗ[ZMod q] ZMod q),
      ∀ x y, b x y = integralH2TraceAtPrimitiveRoot K n hn hζ
        (continuousH1CupProductLifted (p := q) (G := Γ) x y) := by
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
  let P := localTatePairingOneAdjoint K n Z hn
  let c := integralCharacterClassAddEquiv q Γ
  let i : Z ≅ Mu := primitiveRootKummerTrivialIso K n hζ
  let mi := F.map i.hom
  let u := c.trans (AddEquiv.ofBijective mi.hom.toLinearMap.toAddMonoidHom
    (map_bijective_of_coeffIso i 1))
  let f : D ≅ Mu := primeCharacterDualIso K q
  let mf := F.map f.hom
  let v := AddEquiv.ofBijective mf.hom.toLinearMap.toAddMonoidHom
    (map_bijective_of_coeffIso f 1)
  let eD := u.trans v.symm
  let tr := integralH2TraceAtPrimitiveRoot K n hn hζ
  let m := tr.toAddMonoidHom.toZModLinearMap q
  let cup := continuousH1CupProductLifted (p := q) (G := Γ)
  let b : H →ₗ[ZMod q] (H →ₗ[ZMod q] ZMod q) :=
    { toFun := fun x => m.comp (cup x)
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun t x => by
        ext z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hCompat (x y : H) : b x y = P (c x) (eD y) := by
    change tr (cup x y) = localTatePairingOne K n Z hn (c x) (eD y)
    rw [integralH2TraceAtPrimitiveRoot_cup_eq_kummerPairing]
    have hv : mf (eD y) = mi (integralCharacterClass y) := v.apply_symm_apply (u y)
    have h := integralKummerPairing_eq_localTate K n hn (c x) (eD y)
    change primeCharacterKummerPairing K n hn (integralCharacterClass x) (mf (eD y)) = _ at h
    rw [hv] at h
    exact h
  have hb : Function.Bijective b := by
    constructor
    · intro x y hxy
      apply c.injective
      apply hTate.1
      apply AddMonoidHom.ext
      intro z
      obtain ⟨w, rfl⟩ := eD.surjective z
      rw [← hCompat, ← hCompat]
      exact DFunLike.congr_fun hxy w
    · intro l
      let lD := l.toAddMonoidHom.comp eD.symm.toAddMonoidHom
      obtain ⟨x, hx⟩ := hTate.2 lD
      refine ⟨c.symm x, ?_⟩
      apply LinearMap.ext
      intro y
      rw [hCompat, c.apply_symm_apply]
      have h := DFunLike.congr_fun hx (eD y)
      change P x (eD y) = l (eD.symm (eD y)) at h
      rw [eD.symm_apply_apply] at h
      exact h
  exact ⟨LinearEquiv.ofBijective b hb, fun _ _ => rfl⟩

end
end JannsenWingberg.Arithmetic
