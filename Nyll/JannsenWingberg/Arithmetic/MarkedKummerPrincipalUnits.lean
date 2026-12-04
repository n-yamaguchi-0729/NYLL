/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticResidue
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Nyll.JannsenWingberg.Arithmetic.MarkedUnramifiedCup
import Nyll.JannsenWingberg.Arithmetic.PadicDegreeFormula
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Principal-unit subspaces under the supplied marked Kummer comparison

The statements retain the caller's fixed field, normalized Kummer equivalence,
and cup trace. They are independent of constructing that equivalence and its
full tame action. The original power-class and section modules are unchanged.
-/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory LocalFieldTheory SchemeTheory ArithmeticTame
open ProCGroups.ProC
open scoped MonoidAlgebra ValuativeRel

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure Kp
local notation "Gp" => Gal(Ωp/Kp)
local notation "T" => TamePresentation.Carrier p
local notation "R" => ZMod p
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)

local instance markedPrincipalUnitsAbsoluteIsTopologicalGroup (L : Type*) [Field L] :
    IsTopologicalGroup Gal(SeparableClosure L/L) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp L (SeparableClosure L)))

local instance markedPrincipalUnitsSubgroupIsTopologicalGroup (L : Type*) [Field L]
    (U : OpenSubgroup Gal(SeparableClosure L/L)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

private theorem map_principalUnits_eq_cupHyperplane_of_kernel
    (E : Type*) [Field E] [ValuativeRel E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ν : ContinuousH1ZMod (p := p) (G := G))
    (tr : continuousCohomologyZModPLifted p G 2 ≃+ R)
    (b : ContinuousH1ZMod (p := p) (G := G) ≃ₗ[R]
      Module.Dual R (ContinuousH1ZMod (p := p) (G := G)))
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := G) x y))
    (halt : b.toLinearMap.IsAlt) :
    let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    let _ : Module R (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    ∀ (eK : Additive (PowerClassGroup E n) ≃ₗ[R] ContinuousH1ZMod (p := p) (G := G)),
      (∀ x : Eˣ,
        continuousH1CupProductLifted (p := p) (G := G) ν
            (eK (Additive.ofMul (powerClass E n x))) = 0 ↔
          powerClass E n x ∈ (fieldPrincipalUnits E 1).map (powerClass E n)) →
      (AddSubgroup.toZModSubmodule p
        ((fieldPrincipalUnits E 1).map (powerClass E n)).toAddSubgroup).map
          eK.toLinearMap = (b.toLinearMap.flip ν).ker := by
  intro n instPower eK hKernel
  have hUnits (x : Additive (PowerClassGroup E n)) :
      continuousH1CupProductLifted (p := p) (G := G) ν (eK x) = 0 ↔
        x.toMul ∈ (fieldPrincipalUnits E 1).map (powerClass E n) := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective
      ((powMonoidHom p : Eˣ →* Eˣ).range) x.toMul
    have hx : Additive.ofMul (powerClass E n u) = x := congrArg Additive.ofMul hu
    have h : continuousH1CupProductLifted (p := p) (G := G) ν (eK x) = 0 ↔
        powerClass E n u ∈ (fieldPrincipalUnits E 1).map (powerClass E n) := by
      rw [← hx]
      exact hKernel u
    exact h.trans (by rw [show powerClass E n u = x.toMul from hu])
  ext c
  change (∃ x, x.toMul ∈ (fieldPrincipalUnits E 1).map (powerClass E n) ∧ eK x = c) ↔
    b c ν = 0
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hCup := (hUnits x).mpr hx
    have hZero : b ν (eK x) = 0 := (hb ν (eK x)).trans (by rw [hCup, map_zero])
    exact (LinearMap.BilinForm.IsAlt.neg_eq halt ν (eK x)).symm.trans
      ((congrArg (fun z : R => -z) hZero).trans (neg_zero : -(0 : R) = 0))
  · intro hc
    have hZero : b ν c = 0 := (LinearMap.BilinForm.IsAlt.neg_eq halt c ν).symm.trans
      ((congrArg (fun z : R => -z) hc).trans (neg_zero : -(0 : R) = 0))
    have hCup : continuousH1CupProductLifted (p := p) (G := G) ν c = 0 :=
      tr.injective ((hb ν c).symm.trans (hZero.trans (map_zero tr).symm))
    refine ⟨eK.symm c, (hUnits (eK.symm c)).mp ?_, eK.apply_symm_apply c⟩
    rw [eK.apply_symm_apply]
    exact hCup

/-- The normalized Kummer comparison carries the actual first principal units onto the
unramified cup hyperplane of the original marked pairing. The fixed field, primitive root,
Kummer comparison and cup trace are the supplied values throughout this identification. -/
theorem map_padic_markedKummerPrincipalUnits_eq_cupHyperplane
    (Q : Ideal N) [Q.IsMaximal] (eT : T ≃ₜ* PadicTameQuotient p Q)
    (hDegree : (padicTameDegree p Q).comp (ContinuousMonoidHom.toContinuousMonoidHom eT) =
      TamePresentation.degree p)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (padicTameProjection p Q)
    let U := (markedPreimage π J).toOpenSubgroup
    let H := ContinuousH1ZMod (p := p) (G := U)
    ∀ (ν : H) (a : U), ν (Additive.ofMul a) = 1 →
      (∀ g : U, (g : Gp) ∈ padicWildSubgroup p Q → ν (Additive.ofMul g) = 0) →
      ∀ (tr : continuousCohomologyZModPLifted p U 2 ≃+ R)
        (b : H ≃ₗ[R] Module.Dual R H),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := U) x y)) →
        b.toLinearMap.IsAlt →
        let E := IntermediateField.fixedField U.toSubgroup
        ∀ (hFinite : FiniteDimensional Kp E) (hFix : E.fixingSubgroup = U.toSubgroup),
          letI : FiniteDimensional Kp E := hFinite
          letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
          letI : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
          letI : IsNonarchimedeanLocalField E :=
            finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
          letI : Algebra E (SeparableClosure E) :=
            (separableClosure E (AlgebraicClosure E)).algebra
          let A := fixedFieldAbsoluteEquiv Kp U E hFix
          let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
          letI : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
          ∀ {ζE : E} (hζE : IsPrimitiveRoot ζE p)
            (eK : Additive (PowerClassGroup E n) ≃ₗ[R] H),
            (∀ x : Eˣ, primitiveKummerClassOfCharacter E p hζE
              (continuousH1ZModRestriction (p := p)
                (ContinuousMonoidHom.toContinuousMonoidHom A)
                (eK (Additive.ofMul (powerClass E n x)))) =
              separableKummerH1Class E n
                (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x) →
            (AddSubgroup.toZModSubmodule p
              ((fieldPrincipalUnits E 1).map (powerClass E n)).toAddSubgroup).map
                eK.toLinearMap = (b.toLinearMap.flip ν).ker := by
  intro π U H ν a hνa hνWild tr b hb halt E hFinite hFix A n ζE hζE eK hKummer
  let : FiniteDimensional Kp E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : Module (ZMod p) (Additive (PowerClassGroup E n)) := powerClassZModModule E n
  have hνDegree := padic_markedCharacter_eq_zero_of_degree_eq_one p Q eT hDegree s hs J ν hνWild
  apply map_principalUnits_eq_cupHyperplane_of_kernel p E ν tr b hb halt eK
  intro x
  exact fixedFieldAbsoluteEquiv_unramified_cup_eq_zero_iff_principalUnits p Q U ν a
    hνa hνDegree (eK (Additive.ofMul (powerClass E n x))) hFinite hFix hζE x (hKummer x)

/-- The same normalized Kummer comparison on the original finite p-adic base
carries its actual first principal units onto the supplied cup hyperplane.
The original tame quotient, section, fixed field, root, and cup trace are retained. -/
theorem map_padicFiniteExtension_markedKummerPrincipalUnits_eq_cupHyperplane
    (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [QK.IsMaximal] :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let TK := LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK
    ∀ (eT : TamePresentation.Carrier (p ^ f) ≃ₜ* TK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      ∀ (s : TamePresentation.Carrier (p ^ f) →ₜ* Gal(SeparableClosure K/K)),
        let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
          (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
        ∀ (_hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier (p ^ f)))
          (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f))),
          let U := (markedPreimage π J).toOpenSubgroup
          let H := ContinuousH1ZMod (p := p) (G := U)
          ∀ (ν : H) (a : U), ν (Additive.ofMul a) = 1 →
            (∀ g : U, (g : Gal(SeparableClosure K/K)) ∈
              LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK →
                ν (Additive.ofMul g) = 0) →
            ∀ (tr : continuousCohomologyZModPLifted p U 2 ≃+ R)
              (b : H ≃ₗ[R] Module.Dual R H),
              (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := U) x y)) →
              b.toLinearMap.IsAlt →
              let E := IntermediateField.fixedField U.toSubgroup
              ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
                let _ : FiniteDimensional K E := hFinite
                let _ : TopologicalSpace E :=
                  (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
                let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
                let _ : IsNonarchimedeanLocalField E :=
                  finiteExtensionSpectralIsNonarchimedeanLocalField K E
                let _ : Algebra E (SeparableClosure E) :=
                  (separableClosure E (AlgebraicClosure E)).algebra
                let A := fixedFieldAbsoluteEquiv K U E hFix
                let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
                let _ : Module R (Additive (PowerClassGroup E n)) := powerClassZModModule E n
                ∀ {ζE : E} (hζE : IsPrimitiveRoot ζE p)
                  (eK : Additive (PowerClassGroup E n) ≃ₗ[R] H),
                  (∀ x : Eˣ, primitiveKummerClassOfCharacter E p hζE
                    (continuousH1ZModRestriction (p := p)
                      (ContinuousMonoidHom.toContinuousMonoidHom A)
                      (eK (Additive.ofMul (powerClass E n x)))) =
                    separableKummerH1Class E n
                      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x) →
                  (AddSubgroup.toZModSubmodule p
                    ((fieldPrincipalUnits E 1).map (powerClass E n)).toAddSubgroup).map
                      eK.toLinearMap = (b.toLinearMap.flip ν).ker := by
  intro instCharZero instLocal instResidue f TK eT hDegree s π hs J U H
    ν a hνa hνWild tr b hb halt E hFinite hFix instFinite instTopology instVal instLocalE
    instAlgebra A n instPower ζE hζE eK hKummer
  have hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
  have hνDegree (g : U)
      (hg : LocalTame.degree 𝒪[K] K (SeparableClosure K) QK
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK g.1) = 1) :
      ν (Additive.ofMul g) = 0 := by
    apply markedCharacter_eq_zero_of_tameDegree_eq_one p (p ^ f)
      (dvd_pow_self p hf.ne') π s hs J ν ?_ g ?_
    · intro x hx
      apply hνWild x
      apply (QuotientGroup.eq_one_iff (x : Gal(SeparableClosure K/K))).mp
      apply eT.symm.injective
      exact hx.trans (map_one eT.symm).symm
    · have h := DFunLike.congr_fun hDegree (π (g : Gal(SeparableClosure K/K)))
      change LocalTame.degree 𝒪[K] K (SeparableClosure K) QK
        (eT (eT.symm (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK g.1))) =
          TamePresentation.degree (p ^ f) (π (g : Gal(SeparableClosure K/K))) at h
      exact h.symm.trans ((congrArg (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK)
        (eT.apply_symm_apply _)).trans hg)
  apply map_principalUnits_eq_cupHyperplane_of_kernel p E ν tr b hb halt eK
  intro x
  exact fixedFieldAbsoluteEquiv_localUnramified_cup_eq_zero_iff_principalUnits p K QK U ν a
    hνa hνDegree (eK (Additive.ofMul (powerClass E n x))) hFinite hFix hζE x (hKummer x)

end JannsenWingberg.Arithmetic
