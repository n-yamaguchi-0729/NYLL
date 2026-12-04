/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedCompactness
public import Nyll.JannsenWingberg.Arithmetic.TwoStepLifting
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionFiniteLifting
public import Nyll.JannsenWingberg.Arithmetic.LocalTameSection
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Tame.Teichmuller
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Marked recognition from the first two finite wild layers -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ArithmeticTame CyclotomicMarking LowerQCentral

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)
local notation "Tpadic" => TamePresentation.Carrier p

/-- A marked realization through the first two wild layers of every finite model quotient
gives a continuous isomorphism over the normalized tame quotient. The initial realization
is specified by its epimorphism on the first wild layer and a lift to the next layer. -/
theorem exists_marked_equiv_of_initial_twoLayers (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : Tpadic ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hσ : padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1) :
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let πX := Model.tameProjection p h
    let hπX := Model.tameProjection_surjective p h
    (∀ U : OpenNormalSubgroup (Model.Carrier p h),
      let H := Model.Carrier p h ⧸ (U : Subgroup (Model.Carrier p h))
      let m := quotientMarking πX hπX U
      let W := m.toMonoidHom.ker
      let S := ambientTerm W p
      let q₁ := QuotientGroup.mk' (S 1)
      ∃ f : Gp →ₜ* H ⧸ S 1, Function.Surjective f ∧
        (padicWildSubgroup p Q).map f.toMonoidHom = W.map q₁ ∧
        (∀ g : Gp, ∀ x : H, q₁ x = f g → m x = quotientProj (markedImage πX hπX U) (π g)) ∧
        ∃ f' : Gp →ₜ* H ⧸ S 2, (ambientTransition W p (by decide : 1 ≤ 2)).comp f' = f) →
      ∃ g : Gp ≃ₜ* Model.Carrier p h,
        πX.comp (ContinuousMonoidHom.toContinuousMonoidHom g) = π := by
  intro χ h π πX hπX hInitial
  apply exists_marked_equiv_of_finite_realizations p hp Q e hζ hσ
  intro U
  let H := Model.Carrier p h ⧸ (U : Subgroup (Model.Carrier p h))
  let m := quotientMarking πX hπX U
  let W := m.toMonoidHom.ker
  let P := padicWildSubgroup p Q
  let : DiscreteTopology H := QuotientGroup.discreteTopology U.isOpen
  have hW : IsPGroup p W := isPGroup_quotientMarking_ker p πX hπX
    (Model.tameProjection_ker_isProP p h) U
  have hOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (ne_of_gt hp)
  obtain ⟨f, hf, hWild, hMark, hLift⟩ := hInitial U
  obtain ⟨F, hF, _, hRed⟩ := exists_lift_of_twoStep W p hW dvd_rfl P f hf hWild hLift
    (fun j hj g hg hw hl => exists_padic_twoStep_lift p W j hOdd Q hW hj g hg hw hl)
  exact ⟨⟨F, hF, fun g => hMark g (F g) (DFunLike.congr_fun hRed g)⟩⟩


section FiniteExtension

open LocalFieldTheory
open scoped ValuativeRel

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
variable (f depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

local notation "Gfull" => Gal(SeparableClosure K/K)
local notation "Tfull" => TamePresentation.Carrier (p ^ f)
local notation "nfull" => Module.finrank ℚ_[p] K
local notation "Xfull" => FiniteExtensionModel.Carrier p f nfull depth g β a b
local notation "Rfull" => ZMod (p ^ depth)

/-- For an arbitrary finite p-adic extension, the initial two wild layers of
every finite model quotient give the full continuous marked isomorphism. The
higher finite lifts are supplied for the original wild subgroup and the same
root depth; the original ordered presentation and whole tame marking remain
unchanged. The construction of the initial two layers is the remaining input
of this assembly theorem. -/
theorem exists_padicFiniteExtension_markedEquiv_of_initial_twoLayers
    (hp : 2 < p) (hdepth : 0 < depth)
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q
    ∀ (eT : Tfull ≃ₜ* LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q),
      let πK := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q)
      (∀ i ≤ depth, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ i) →
        ∀ u ∈ P, u ζ = ζ) →
      (∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (depth + 1)) ∧
        ∃ u ∈ P, u ζ ≠ ζ) →
      ∀ {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ depth))
        (χ : Tfull →ₜ* Rfullˣ),
        (∀ u : Gfull, χ (πK u) = hζ.autToPow K u) →
        (χ (TamePresentation.sigma (p ^ f)) : Rfull) =
          PadicInt.toZModPow depth (g : ℤ_[p]) →
        χ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1 →
        (∀ j : ℕ, PadicInt.toZModPow depth
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((χ (TamePresentation.tau (p ^ f)))⁻¹) : Rfull) ^ j) →
        let πX := FiniteExtensionModel.tameProjection p f nfull depth g β a b hf
        let hπX := FiniteExtensionModel.tameProjection_surjective p f nfull depth g β a b hf
        (∀ U : OpenNormalSubgroup Xfull,
          let H := Xfull ⧸ U.toSubgroup
          let m := quotientMarking πX hπX U
          let W := m.toMonoidHom.ker
          let S := ambientTerm W (p ^ depth)
          let q₁ := QuotientGroup.mk' (S 1)
          ∃ r : Gfull →ₜ* H ⧸ S 1, Function.Surjective r ∧
            P.map r.toMonoidHom = W.map q₁ ∧
            (∀ u : Gfull, ∀ x : H, q₁ x = r u →
              m x = quotientProj (markedImage πX hπX U) (πK u)) ∧
            ∃ r' : Gfull →ₜ* H ⧸ S 2,
              (ambientTransition W (p ^ depth) (by decide : 1 ≤ 2)).comp r' = r) →
          ∃ e : Gfull ≃ₜ* Xfull,
            πX.comp (ContinuousMonoidHom.toContinuousMonoidHom e) = πK := by
  intro instLocal P eT πK hFixed hMoved ζ hζ χ hAction hχσ hχτ hβ πX hπX hInitial
  let : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  have hπK : Function.Surjective πK :=
    eT.symm.surjective.comp (LocalTame.projection_surjective 𝒪[K] K (SeparableClosure K) Q)
  have hKer : πK.toMonoidHom.ker = P :=
    LocalTame.markedProjection_ker 𝒪[K] K (SeparableClosure K) Q (p ^ f) eT
  have hP : HasPGroupOpenNormalBasis p πK.toMonoidHom.ker := by
    rw [hKer]
    exact normalizationWildImage_hasPGroupOpenNormalBasis 𝒪[K] K (SeparableClosure K) Q p
  apply exists_padicFiniteExtension_markedEquiv_of_finite_realizations
    p K f depth hf g β a b hp hdepth πK hπK hP hζ χ hAction hχσ hχτ hβ
  intro U
  let H := Xfull ⧸ U.toSubgroup
  let m := quotientMarking πX hπX U
  let W := m.toMonoidHom.ker
  let : DiscreteTopology H := QuotientGroup.discreteTopology U.isOpen
  have hW : IsPGroup p W := isPGroup_quotientMarking_ker p πX hπX
    (FiniteExtensionModel.tameProjection_ker_isProP p f nfull depth g β a b hf) U
  obtain ⟨r, hr, hWild, hMark, hLift⟩ := hInitial U
  obtain ⟨F, hF, _, hRed⟩ := exists_actualPadicFiniteExtension_finite_lift
    p hp K Q depth hFixed hMoved H W hW r hr hWild hLift
  exact ⟨⟨F, hF, fun u => hMark u (F u) (DFunLike.congr_fun hRed u)⟩⟩

end FiniteExtension

end JannsenWingberg.Arithmetic
