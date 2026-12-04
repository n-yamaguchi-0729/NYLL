/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticRecognition
public import Nyll.JannsenWingberg.Arithmetic.FiniteCrossedHom
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteCoefficientCount
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelWildKernel
public import Nyll.JannsenWingberg.Lifting.MarkedQuotientLifts

/-! # Assembly from the finite marked arithmetic realizations -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp ProCGroups ProCGroups.ProC
open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)
local notation "T" => TamePresentation.Carrier p

/-- Finite marked arithmetic realizations of the model quotients give a continuous
equivalence over the normalized tame group. -/
theorem exists_marked_equiv_of_finite_realizations (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hσ : padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1) :
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let πX := Model.tameProjection p h
    let hπX := Model.tameProjection_surjective p h
    (∀ U : OpenNormalSubgroup (Model.Carrier p h), Nonempty (MarkedEpimorphism π πX hπX U)) →
      ∃ g : Gp ≃ₜ* Model.Carrier p h,
        πX.comp (ContinuousMonoidHom.toContinuousMonoidHom g) = π := by
  intro χ h π πX hπX hExists
  have hP : HasPGroupOpenNormalBasis p πX.toMonoidHom.ker :=
    Model.tameProjection_ker_isProP p h
  have hFinite (U : OpenNormalSubgroup (Model.Carrier p h)) :
      Finite (MarkedEpimorphism π πX hπX U) :=
    finite_markedEpimorphism_of_finite_crossedHom p
      (fun A _ _ hA hExponent => finite_padicCrossedHom p A hA hExponent)
      π πX hπX hP U
  obtain ⟨f, hf, hm⟩ :=
    exists_marked_epimorphism_of_finite_quotient_markings π πX hπX hFinite hExists
  obtain ⟨g, hg⟩ := exists_marked_equiv_of_arithmetic_epimorphism p hp Q e hζ hσ f hf hm
  exact ⟨g, hg.symm ▸ hm⟩


section FiniteExtension

open LocalFieldTheory

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
variable (f depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

local notation "Gfull" => Gal(SeparableClosure K/K)
local notation "Tfull" => TamePresentation.Carrier (p ^ f)
local notation "nfull" => Module.finrank ℚ_[p] K
local notation "Xfull" => FiniteExtensionModel.Carrier p f nfull depth g β a b
local notation "πfull" => FiniteExtensionModel.tameProjection p f nfull depth g β a b hf
local notation "Rfull" => ZMod (p ^ depth)

local instance markedCompactnessAbsoluteIsTopologicalGroup : IsTopologicalGroup Gfull :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance : CompactSpace Gfull :=
  inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

/-- Finite realizations with the original whole tame marking assemble into a
continuous isomorphism for every finite p-adic base. Finiteness of each marked
realization set comes from the actual crossed-homomorphism count for that base. -/
theorem exists_padicFiniteExtension_markedEquiv_of_finite_realizations
    (hp : 2 < p) (hdepth : 0 < depth)
    (πK : Gfull →ₜ* Tfull) (hπK : Function.Surjective πK)
    (hP : HasPGroupOpenNormalBasis p πK.toMonoidHom.ker)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ depth))
    (χ : Tfull →ₜ* Rfullˣ)
    (hAction : ∀ u : Gfull, χ (πK u) = hζ.autToPow K u)
    (hχσ : (χ (TamePresentation.sigma (p ^ f)) : Rfull) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (TamePresentation.tau (p ^ f)))⁻¹) : Rfull) ^ j) :
    let hπX := FiniteExtensionModel.tameProjection_surjective p f nfull depth g β a b hf
    (∀ U : OpenNormalSubgroup Xfull, Nonempty (MarkedEpimorphism πK πfull hπX U)) →
      ∃ e : Gfull ≃ₜ* Xfull,
        (πfull).comp (ContinuousMonoidHom.toContinuousMonoidHom e) = πK := by
  intro hπX hExists
  have hPfull : HasPGroupOpenNormalBasis p (πfull).toMonoidHom.ker :=
    FiniteExtensionModel.tameProjection_ker_isProP p f nfull depth g β a b hf
  have hFinite (U : OpenNormalSubgroup Xfull) : Finite (MarkedEpimorphism πK πfull hπX U) :=
    finite_markedEpimorphism_of_finite_crossedHom p
      (fun A _ _ hA hExponent => finite_padicFiniteExtensionCrossedHom p K A hA hExponent)
      πK πfull hπX hPfull U
  obtain ⟨F, hF, hm⟩ := exists_marked_epimorphism_of_finite_quotient_markings
    πK πfull hπX hFinite hExists
  obtain ⟨e, _, he⟩ := exists_padicFiniteExtension_markedEquiv_of_epimorphism
    p K f depth hf g β a b hp hdepth πK hπK hP hζ χ hAction hχσ hχτ hβ F hF hm
  exact ⟨e, he⟩

end FiniteExtension

end JannsenWingberg.Arithmetic
