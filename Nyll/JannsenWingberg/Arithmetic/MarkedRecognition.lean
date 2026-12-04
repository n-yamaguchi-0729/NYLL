/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedCharacterDimension
public import Nyll.JannsenWingberg.Cohomology.CupRecognition
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCount
public import Nyll.JannsenWingberg.Cohomology.ModelH2Bound
public import Nyll.JannsenWingberg.Tame.Teichmuller
public import Nyll.GaloisCohomology.ProfiniteIntegers.ZModPrimeKernel
public import Nyll.ValuedFieldTheory.LocalField.Padic.ReductionCompatibility

/-! # Comparing the arithmetic and model degree-one characters -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open ClassFieldTower.Cohomology ClassFieldTower.ProP ProCGroups.ProC
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)
local notation "T" => TamePresentation.Carrier p

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

local instance {H T₀ : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group T₀] [TopologicalSpace T₀] (π : H →ₜ* T₀) (J : OpenNormalSubgroup T₀) :
    IsTopologicalGroup (markedPreimage π J) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage π J : Subgroup H)))

private theorem exists_stageTeichmullerCharacter (χ : T →ₜ* (ZMod p)ˣ)
    (hσ : χ (TamePresentation.sigma p) = 1)
    (J : OpenNormalSubgroup T) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker) :
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    ∃ η : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ,
      η (quotientProj J (TamePresentation.sigma p)) = 1 ∧
      η (quotientProj J (TamePresentation.tau p)) = h ∧ h ^ (p - 1) = 1 := by
  intro h
  let χJ := QuotientGroup.lift (J : Subgroup T) χ.toMonoidHom hJ
  let η := (teichmullerUnits p).comp χJ
  refine ⟨η, ?_, rfl, ?_⟩
  · change teichmullerUnits p (χ (TamePresentation.sigma p)) = 1
    rw [hσ, map_one]
  · change teichmullerUnits p (χ (TamePresentation.tau p)) ^ (p - 1) = 1
    have hc : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    rw [← map_pow, ← hc, pow_card_eq_one', map_one]

private theorem surjective_markedCharacterPullback (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker)
    (η : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hησ : η (quotientProj J (TamePresentation.sigma p)) = 1)
    (hητ : η (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (f : Gp →ₜ* Model.Carrier p h) (hf : Function.Surjective f)
    (hm : (Model.tameProjection p h).comp f =
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)) :
    Function.Surjective (fun c :
      markedPreimage (Model.tameProjection p h) J →ₜ* Multiplicative (ZMod p) =>
        c.comp (markedRestriction f hm J)) := by
  have hA := card_markedPreimageCharacters p Q e hζ J hJ
  have hX := Model.card_openTamePreimage_characters p hp h J η hησ hητ hh
  let : Finite (markedPreimage
      ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)) J
      →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact character_pullback_surjective_of_nat_card_eq p (markedRestriction f hm J)
    (markedRestriction_surjective f hf hm J) (hX.trans hA.symm)

/-- A marked arithmetic epimorphism is injective once its degree-two pullbacks on the
cyclotomically trivial tame preimages are injective. The degree-one hypothesis is discharged
by the actual arithmetic and model character counts. -/
theorem injective_marked_arithmetic_epimorphism_of_cofinalH2 (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hσ : padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1) :
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    ∀ (f : Gp →ₜ* Model.Carrier p h) (_ : Function.Surjective f)
      (hm : (Model.tameProjection p h).comp f = π),
      (∀ J : OpenNormalSubgroup T, J.toSubgroup ≤ χ.toMonoidHom.ker →
        Function.Injective
          (continuousCohomologyZModPMapLifted p (markedRestriction f hm J) 2).hom) →
      Function.Injective f := by
  intro χ h π f hf hm h₂
  let πX := Model.tameProjection p h
  have hπ : Function.Surjective π :=
    e.symm.surjective.comp (padicTameProjection_surjective p Q)
  have hker : π.toMonoidHom.ker = padicWildSubgroup p Q := by
    ext g
    change e.symm (padicTameProjection p Q g) = 1 ↔ g ∈ padicWildSubgroup p Q
    rw [← map_one e.symm, e.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  have hP : HasPGroupOpenNormalBasis p π.toMonoidHom.ker := by
    rw [hker]
    exact padicWildSubgroup_hasPGroupOpenNormalBasis p Q
  let K := ProCGroups.ProC.OpenNormalSubgroup.ker χ
  let family : Set (OpenNormalSubgroup T) := {J | J ≤ K}
  have hfamily (J : OpenNormalSubgroup T) : ∃ I ∈ family, I ≤ J := by
    have hi : J ⊓ K ∈ family := by
      change J ⊓ K ≤ K
      exact inf_le_right
    exact ⟨J ⊓ K, hi, inf_le_left⟩
  apply injective_of_cofinal_character_surjective_H2_injective p π πX hπ hP f hf hm
    family hfamily
  · intro J hJ
    obtain ⟨η, hησ, hητ, hh⟩ := exists_stageTeichmullerCharacter p χ hσ J hJ
    exact surjective_markedCharacterPullback p hp Q e hζ h J hJ η hησ hητ hh f hf hm
  · exact fun J hJ => h₂ J hJ

private theorem injective_markedCupStage (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker)
    (η : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hησ : η (quotientProj J (TamePresentation.sigma p)) = 1)
    (hητ : η (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (f : Gp →ₜ* Model.Carrier p h) (hf : Function.Surjective f)
    (hm : (Model.tameProjection p h).comp f =
      (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    (∃ a b : ContinuousH1ZMod (p := p) (G := markedPreimage π J),
      continuousH1CupProductLifted (p := p) (G := markedPreimage π J) a b ≠ 0) →
    Function.Injective (continuousCohomologyZModPMapLifted p (markedRestriction f hm J) 2).hom := by
  intro π hCup
  let q := markedRestriction f hm J
  obtain ⟨hFin, hBound⟩ :=
    Model.finite_H2_and_finrank_le_one_on_tamePreimage p h J η hησ hητ hh
  have hChar := surjective_markedCharacterPullback p hp Q e hζ h J hJ η hησ hητ hh f hf hm
  have hOne := surjective_H1_of_surjective_characters (p := p) q hChar
  exact injective_H2_pullback_of_cup (p := p) q hOne hFin hBound hCup

/-- A marked arithmetic epimorphism is injective if the arithmetic cup product is nonzero
on the open preimages of the tame subgroups in the cyclotomic kernel. -/
theorem injective_marked_arithmetic_epimorphism_of_cofinal_cups (hp : 2 < p)
    (Q : Ideal B) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (hσ : padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1) :
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let h := teichmullerUnits p (χ (TamePresentation.tau p))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    ∀ (f : Gp →ₜ* Model.Carrier p h) (_ : Function.Surjective f),
      (Model.tameProjection p h).comp f = π →
      (∀ J : OpenNormalSubgroup T, J.toSubgroup ≤ χ.toMonoidHom.ker →
        ∃ a b : ContinuousH1ZMod (p := p) (G := markedPreimage π J),
          continuousH1CupProductLifted (p := p) (G := markedPreimage π J) a b ≠ 0) →
      Function.Injective f := by
  intro χ h π f hf hm hCup
  have hStages (J : OpenNormalSubgroup T) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker) :
      Function.Injective
        (continuousCohomologyZModPMapLifted p (markedRestriction f hm J) 2).hom := by
    obtain ⟨η, hησ, hητ, hh⟩ := exists_stageTeichmullerCharacter p χ hσ J hJ
    exact injective_markedCupStage p hp Q e hζ h J hJ η hησ hητ hh f hf hm (hCup J hJ)
  exact injective_marked_arithmetic_epimorphism_of_cofinalH2 p hp Q e hζ hσ f hf hm hStages


section FiniteExtension

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable (f depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

local notation "Gfull" => Gal(SeparableClosure K/K)
local notation "Tfull" => TamePresentation.Carrier (p ^ f)
local notation "nfull" => Module.finrank ℚ_[p] K
local notation "Xfull" => FiniteExtensionModel.Carrier p f nfull depth g β a b
local notation "πfull" => FiniteExtensionModel.tameProjection p f nfull depth g β a b hf
local notation "Rfull" => ZMod (p ^ depth)

local instance : IsTopologicalGroup Gfull :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

/-- The actual integral character count on a finite p-adic extension and the full
model count make pullback on mod-p characters surjective. The coefficient inclusion
is the native multiplication map into the same positive prime-power ring, and the
preimages and indices are those of the specified whole tame quotient. -/
theorem surjective_padicFiniteExtension_modelCharacterPullback
    (hp : 2 < p) (hdepth : 0 < depth)
    (πK : Gfull →ₜ* Tfull) (hπK : Function.Surjective πK)
    (J : OpenNormalSubgroup Tfull)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ depth))
    (hFixed : ∀ y : markedPreimage πK J, (y : Gfull) ζ = ζ)
    (χ : Tfull ⧸ (J : Subgroup Tfull) →* Rfullˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : Rfull) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : Rfull) ^ j)
    (F : Gfull →ₜ* Xfull) (hF : Function.Surjective F) (hm : (πfull).comp F = πK) :
    Function.Surjective (fun c : markedPreimage πfull J →ₜ* Multiplicative (ZMod p) =>
      c.comp (markedRestriction F hm J)) := by
  let A := markedPreimage πK J
  let X := markedPreimage πfull J
  let u : A →ₜ* X := markedRestriction F hm J
  have hu : Function.Surjective u := markedRestriction_surjective F hF hm J
  have hIndex : A.toSubgroup.index = J.toSubgroup.index :=
    Subgroup.index_comap_of_surjective J.toSubgroup hπK
  have suppliedArithmetic := card_padicFiniteExtension_openCharacters_of_fixed_primitiveRoot
    p K A.toOpenSubgroup depth hζ hFixed
  have hA : Nat.card (A →ₜ* Multiplicative Rfull) =
      (p ^ depth) ^ (nfull * J.toSubgroup.index + 2) := by
    exact suppliedArithmetic.trans
      (congrArg (fun i => (p ^ depth) ^ (nfull * i + 2)) hIndex)
  have hX : Nat.card (X →ₜ* Multiplicative Rfull) =
      (p ^ depth) ^ (nfull * J.toSubgroup.index + 2) :=
    FiniteExtensionModel.card_integral_openTamePreimage_characters
      p hp f nfull depth hf g β a b J χ hχσ hχτ hβ
  let : Finite (A →ₜ* Multiplicative Rfull) :=
    Nat.finite_of_card_ne_zero (hA ▸
      pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have hIntegral : Function.Surjective (fun c : X →ₜ* Multiplicative Rfull => c.comp u) :=
    character_pullback_surjective_of_nat_card_eq (p ^ depth) u hu (hX.trans hA.symm)
  have hDepth : depth - 1 + 1 = depth := Nat.sub_add_cancel (Nat.succ_le_of_lt hdepth)
  let e : ZMod (p ^ (depth - 1 + 1)) ≃+ Rfull :=
    (ZMod.ringEquivCongr (congrArg (fun j => p ^ j) hDepth)).toAddEquiv
  let iAdd : ZMod p →+ Rfull := e.toAddMonoidHom.comp (ZMod.mulPowPrime p (depth - 1))
  let i : Multiplicative (ZMod p) →ₜ* Multiplicative Rfull :=
    ⟨iAdd.toMultiplicative, continuous_of_discreteTopology⟩
  have hi : Function.Injective i := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    exact (e.injective.comp
      (ZMod.mulPowPrime_injective (Fact.out : p.Prime).ne_zero (depth - 1)))
        (congrArg Multiplicative.toAdd hxy)
  exact character_pullback_surjective_of_injective_coefficients u hu i hi hIntegral


omit [FiniteDimensional ℚ_[p] K] in
private theorem finite_modelH2_of_integral_character
    (hp : 2 < p) (hdepth : 0 < depth) (J : OpenNormalSubgroup Tfull)
    (χ : Tfull ⧸ (J : Subgroup Tfull) →* Rfullˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : Rfull) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : Rfull) ^ j) :
    Finite (continuousCohomologyZModPLifted p (markedPreimage πfull J) 2) ∧
      Module.finrank (ZMod p)
        (continuousCohomologyZModPLifted p (markedPreimage πfull J) 2) ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdepth.ne'
  let red : ZMod (p ^ (d + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero d)) (ZMod p)
  let χp : Tfull ⧸ (J : Subgroup Tfull) →* (ZMod p)ˣ :=
    (Units.map red.toMonoidHom).comp χ
  have hReduction (z : ℤ_[p]) : red (PadicInt.toZModPow (d + 1) z) =
      PadicInt.toZMod z :=
    DFunLike.congr_fun (LocalFieldTheory.DiscreteValuationField.toZMod_comp_toZModPow p d) z
  apply FiniteExtensionModel.finite_H2_and_finrank_le_one_on_tamePreimage
    p hp f nfull (d + 1) hf g β a b J χp
  · change red (χ (quotientProj J (TamePresentation.sigma (p ^ f))) :
      ZMod (p ^ (d + 1))) = PadicInt.toZMod (g : ℤ_[p])
    rw [hχσ, hReduction]
  · change Units.map red.toMonoidHom
      (χ (quotientProj J (TamePresentation.tau (p ^ f)))) ^ (p - 1) = 1
    rw [← map_pow, hχτ, map_one]
  · intro j
    change PadicInt.toZMod (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      red (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
        ZMod (p ^ (d + 1))) ^ j
    rw [← hReduction, hβ, map_pow]

/-- Cofinal character and cup comparison detects the whole kernel of a marked
finite-extension model epimorphism. The supplied prime-power root and character
on the specified full tame quotient determine the cofinal family; the original
model depth, ordered relation, and every tame marking remain unchanged. -/
theorem injective_padicFiniteExtension_modelEpimorphism_of_cofinal_cups
    (hp : 2 < p) (hdepth : 0 < depth)
    (πK : Gfull →ₜ* Tfull) (hπK : Function.Surjective πK)
    (hP : HasPGroupOpenNormalBasis p πK.toMonoidHom.ker)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ depth))
    (χ : Tfull →ₜ* Rfullˣ)
    (hFixed : ∀ u : Gfull, χ (πK u) = 1 → u ζ = ζ)
    (hχσ : (χ (TamePresentation.sigma (p ^ f)) : Rfull) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (TamePresentation.tau (p ^ f)) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (TamePresentation.tau (p ^ f)))⁻¹) : Rfull) ^ j)
    (F : Gfull →ₜ* Xfull) (hF : Function.Surjective F) (hm : (πfull).comp F = πK)
    (hCup : ∀ J : OpenNormalSubgroup Tfull, J.toSubgroup ≤ χ.toMonoidHom.ker →
      ∃ u v : ContinuousH1ZMod (p := p) (G := markedPreimage πK J),
        continuousH1CupProductLifted (p := p) (G := markedPreimage πK J) u v ≠ 0) :
    Function.Injective F := by
  let : CompactSpace Gfull :=
    inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let C := ProCGroups.ProC.OpenNormalSubgroup.ker χ
  let family : Set (OpenNormalSubgroup Tfull) := {J | J ≤ C}
  have hfamily (J : OpenNormalSubgroup Tfull) : ∃ I ∈ family, I ≤ J := by
    refine ⟨J ⊓ C, ?_, inf_le_left⟩
    change J ⊓ C ≤ C
    exact inf_le_right
  have hChar (J : OpenNormalSubgroup Tfull) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker) :
      Function.Surjective (fun c : markedPreimage πfull J →ₜ* Multiplicative (ZMod p) =>
        c.comp (markedRestriction F hm J)) := by
    let χJ : Tfull ⧸ (J : Subgroup Tfull) →* Rfullˣ :=
      QuotientGroup.lift (J : Subgroup Tfull) χ.toMonoidHom hJ
    apply surjective_padicFiniteExtension_modelCharacterPullback
      p K f depth hf g β a b hp hdepth πK hπK J hζ
      (fun y => hFixed y.1 (MonoidHom.mem_ker.mp (hJ y.2))) χJ
      hχσ hχτ hβ F hF hm
  apply injective_of_cofinal_character_surjective_H2_injective
    p πK πfull hπK hP F hF hm family hfamily
  · exact fun J hJ => hChar J hJ
  · intro J hJ
    let χJ : Tfull ⧸ (J : Subgroup Tfull) →* Rfullˣ :=
      QuotientGroup.lift (J : Subgroup Tfull) χ.toMonoidHom hJ
    obtain ⟨hFinite, hBound⟩ := finite_modelH2_of_integral_character
      p K f depth hf g β a b hp hdepth J χJ hχσ hχτ hβ
    have hOne := surjective_H1_of_surjective_characters (p := p)
      (markedRestriction F hm J) (hChar J hJ)
    exact injective_H2_pullback_of_cup (p := p) (markedRestriction F hm J)
      hOne hFinite hBound (hCup J hJ)

end FiniteExtension

end JannsenWingberg.Arithmetic
