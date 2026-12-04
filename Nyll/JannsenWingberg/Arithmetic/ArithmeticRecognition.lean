/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticCup
public import Nyll.JannsenWingberg.Arithmetic.MarkedRecognition

/-! # Recognition of an actual p-adic marked epimorphism -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp ProCGroups
open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)
local notation "T" => TamePresentation.Carrier p

/-- Every continuous epimorphism from the p-adic absolute Galois group to the model
that preserves the normalized tame marking is a continuous multiplicative equivalence. -/
theorem exists_marked_equiv_of_arithmetic_epimorphism (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hσ : padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1) :
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    ∀ (f : Gp →ₜ* Model.Carrier p h), Function.Surjective f →
      (Model.tameProjection p h).comp f = π →
      ∃ g : Gp ≃ₜ* Model.Carrier p h, ContinuousMonoidHom.toContinuousMonoidHom g = f := by
  intro χ h π f hf hm
  have hInjective :=
    injective_marked_arithmetic_epimorphism_of_cofinal_cups p hp Q e hζ hσ f hf hm
      (fun J hJ => exists_markedPreimageCup_of_local p (finiteExtensionHasNonzeroCup p) Q e hζ J hJ)
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous_toFun
    ⟨hInjective, hf⟩, rfl⟩


section FiniteExtension

open ClassFieldTower.Cohomology ClassFieldTower.ProP ProCGroups.ProC

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable (f depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

local notation "Gfull" => Gal(SeparableClosure K/K)
local notation "Tfull" => TamePresentation.Carrier (p ^ f)
local notation "nfull" => Module.finrank ℚ_[p] K
local notation "Xfull" => FiniteExtensionModel.Carrier p f nfull depth g β a b
local notation "πfull" => FiniteExtensionModel.tameProjection p f nfull depth g β a b hf
local notation "Rfull" => ZMod (p ^ depth)

local instance arithmeticRecognitionAbsoluteIsTopologicalGroup : IsTopologicalGroup Gfull :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance : CompactSpace Gfull :=
  inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

/-- An epimorphism from the original finite-extension absolute Galois group
onto the full model is an isomorphism over its specified whole tame quotient.
The actual root character supplies the cofinal fixed fields; their nonzero
cups and the character counts discharge all cohomological recognition inputs. -/
theorem exists_padicFiniteExtension_markedEquiv_of_epimorphism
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
        (↑((χ (TamePresentation.tau (p ^ f)))⁻¹) : Rfull) ^ j)
    (F : Gfull →ₜ* Xfull) (hF : Function.Surjective F) (hm : (πfull).comp F = πK) :
    ∃ e : Gfull ≃ₜ* Xfull, ContinuousMonoidHom.toContinuousMonoidHom e = F ∧
      (πfull).comp (ContinuousMonoidHom.toContinuousMonoidHom e) = πK := by
  have hpPrime : p.Prime := Fact.out
  have hFixed (u : Gfull) (hu : χ (πK u) = 1) : u ζ = ζ := by
    have hχu : hζ.autToPow K u = 1 := (hAction u).symm.trans hu
    rw [← hζ.autToPow_spec K u, hχu, Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow hdepth.ne' hpPrime.one_lt).ne', pow_one]
  have hPower : p ^ depth = p ^ (depth - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hdepth)]
  have hRootp : IsPrimitiveRoot (ζ ^ (p ^ (depth - 1))) p :=
    IsPrimitiveRoot.pow (pow_pos hpPrime.pos depth) hζ hPower
  have hInjective := injective_padicFiniteExtension_modelEpimorphism_of_cofinal_cups
    p K f depth hf g β a b hp hdepth πK hπK hP hζ χ hFixed hχσ hχτ hβ F hF hm
    (fun J hJ => by
      apply exists_padicFiniteExtension_openCup_of_fixed_primitiveRoot p
        (finiteExtensionHasNonzeroCup p) K (markedPreimage πK J).toOpenSubgroup hRootp
      intro u
      rw [map_pow, hFixed u.1 (MonoidHom.mem_ker.mp (hJ u.2))])
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 F.toMonoidHom F.continuous_toFun
    ⟨hInjective, hF⟩, rfl, hm⟩

end FiniteExtension

end JannsenWingberg.Arithmetic
