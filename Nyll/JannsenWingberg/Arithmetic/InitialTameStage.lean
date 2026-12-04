/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrescribedTameSection
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Tame.TameFiniteStages
import Mathlib.Algebra.Module.ZMod
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
import Mathlib.LinearAlgebra.Dual.Lemmas
import Nyll.JannsenWingberg.Tame.TameCharacters
import Nyll.ValuedFieldTheory.LocalField.Padic.ReductionCompatibility
public import Nyll.ValuedFieldTheory.LocalField.Padic.Teichmuller

/-! # The normalized arithmetic section and the initial tame stage -/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

variable {p : ℕ} [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])

/-- The normalized model has Frobenius scalar one. The actual arithmetic section
can be chosen with this scalar and the model Teichmüller inertia scalar on the `p²`-th roots. -/
theorem exists_normalized_padicTameSection_primeSquare
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hσ : padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ)
      (e (TamePresentation.sigma p)) = 1) :
    let χ := padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ)
    let h := teichmullerUnits p (χ (e (TamePresentation.tau p)))
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    ∃ s : TamePresentation.Carrier p →ₜ* Gp,
      π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier p) ∧
      padicPrimeSquareCyclotomicCharacter hζ (s (TamePresentation.sigma p)) = 1 ∧
      padicPrimeSquareCyclotomicCharacter hζ (s (TamePresentation.tau p)) =
        Units.map (PadicInt.toZModPow 2).toMonoidHom h := by
  intro χ h π
  let lift : (ZMod p)ˣ →ₜ* (ZMod (p ^ 2))ˣ :=
    ⟨(Units.map (PadicInt.toZModPow 2).toMonoidHom).comp (teichmullerUnits p),
      continuous_of_discreteTopology⟩
  let β := lift.comp χ
  have hβ (t : PadicTameQuotient p Q) :
      ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (β t) = χ t := by
    change ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))
      (Units.map (PadicInt.toZModPow 2).toMonoidHom (teichmullerUnits p (χ t))) = χ t
    rw [unitsMap_toZModPow p 1, toZMod_teichmullerUnits]
  obtain ⟨s₀, hs₀, hcycl⟩ := exists_padicTameSection_with_cyclotomic_action Q hζ β hβ
  let s := s₀.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  refine ⟨s, ?_, ?_, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro t
    change e.symm (padicTameProjection p Q (s₀ (e t))) = t
    rw [show padicTameProjection p Q (s₀ (e t)) = e t from DFunLike.congr_fun hs₀ (e t),
      e.symm_apply_apply]
  · change padicPrimeSquareCyclotomicCharacter hζ (s₀ (e (TamePresentation.sigma p))) = 1
    rw [show padicPrimeSquareCyclotomicCharacter hζ (s₀ (e (TamePresentation.sigma p))) =
      β (e (TamePresentation.sigma p)) from DFunLike.congr_fun hcycl _]
    change lift (χ (e (TamePresentation.sigma p))) = 1
    rw [show χ (e (TamePresentation.sigma p)) = 1 from hσ, map_one]
  · have ht := DFunLike.congr_fun hcycl (e (TamePresentation.tau p))
    change padicPrimeSquareCyclotomicCharacter hζ (s₀ (e (TamePresentation.tau p))) =
      lift (χ (e (TamePresentation.tau p))) at ht
    exact ht

end JannsenWingberg.CyclotomicMarking

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC TamePresentation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

/-- In the original split group, a factorial tame stage kills the prescribed
finite tame character and section image, and its preimage has exactly the
original wild image in the chosen finite quotient. -/
theorem exists_factorialStage_with_wild_image_of_split
    (q M : ℕ) (hq : 1 < q) (hM : 0 < M)
    {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →ₜ* TamePresentation.Carrier q) (s : TamePresentation.Carrier q →ₜ* G)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    {C : Type*} [Group C] [TopologicalSpace C] [DiscreteTopology C]
    (χ : TamePresentation.Carrier q →ₜ* C) (U : OpenNormalSubgroup G) :
    ∃ (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier q)),
      (J : Subgroup (TamePresentation.Carrier q)) = stageKernel q M m ∧
      (J : Subgroup (TamePresentation.Carrier q)) ≤ χ.toMonoidHom.ker ∧
      (J : Subgroup (TamePresentation.Carrier q)) ≤
        (U : Subgroup G).comap s.toMonoidHom ∧
      (markedPreimage π J : Subgroup G).map (quotientProj U).toMonoidHom =
        π.toMonoidHom.ker.map (quotientProj U).toMonoidHom := by
  let F := OpenNormalSubgroup.comap s.toMonoidHom s.continuous_toFun U
  let B := OpenNormalSubgroup.ker χ
  obtain ⟨m, hm⟩ := exists_stageKernel_le_openNormalSubgroup
    (Nat.zero_lt_one.trans hq) M (F ⊓ B)
  let J : OpenNormalSubgroup (TamePresentation.Carrier q) :=
    ⟨⟨stageKernel q M m, stageKernel_isOpen hq hM m⟩, stageKernel_normal q M m⟩
  have hF : (J : Subgroup (TamePresentation.Carrier q)) ≤ (F : Subgroup _) :=
    fun t ht => (hm ht).1
  have hB : (J : Subgroup (TamePresentation.Carrier q)) ≤ (B : Subgroup _) :=
    fun t ht => (hm ht).2
  refine ⟨m, J, rfl, hB, hF, ?_⟩
  let r := quotientProj U
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hπx : π x ∈ (J : Subgroup (TamePresentation.Carrier q)) := hx
    have hU : s (π x) ∈ (U : Subgroup G) := hF hπx
    have hπs : π (s (π x)) = π x := DFunLike.congr_fun hs (π x)
    refine ⟨x * (s (π x))⁻¹, MonoidHom.mem_ker.mpr ?_, ?_⟩
    · change π (x * (s (π x))⁻¹) = 1
      rw [map_mul, map_inv, hπs, mul_inv_cancel]
    · change r (x * (s (π x))⁻¹) = r x
      rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hU, inv_one, mul_one]
  · apply Subgroup.map_mono
    intro x hx
    change π x ∈ (J : Subgroup (TamePresentation.Carrier q))
    rw [show π x = 1 from MonoidHom.mem_ker.mp hx]
    exact (J : Subgroup (TamePresentation.Carrier q)).one_mem

end JannsenWingberg

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.ProC TamePresentation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)

/-- A factorial stage can simultaneously kill a discrete tame character and the tame
section in the chosen finite model quotient. Its open preimage has exactly the original
wild image in that quotient. -/
theorem exists_factorialStage_with_wild_image {M : ℕ} (hM : 0 < M)
    {C : Type*} [Group C] [TopologicalSpace C] [DiscreteTopology C]
    (χ : TamePresentation.Carrier p →ₜ* C) (U : OpenNormalSubgroup (Model.Carrier p h)) :
    ∃ (m : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier p)),
      (J : Subgroup (TamePresentation.Carrier p)) = stageKernel p M m ∧
      (J : Subgroup (TamePresentation.Carrier p)) ≤ χ.toMonoidHom.ker ∧
      (J : Subgroup (TamePresentation.Carrier p)) ≤
        (U : Subgroup (Model.Carrier p h)).comap (tameSection p h).toMonoidHom ∧
      (markedPreimage (tameProjection p h) J : Subgroup (Model.Carrier p h)).map
        (quotientProj U).toMonoidHom =
        (tameProjection p h).toMonoidHom.ker.map (quotientProj U).toMonoidHom := by
  exact exists_factorialStage_with_wild_image_of_split p M
    (Fact.out : p.Prime).one_lt hM (tameProjection p h) (tameSection p h)
    (tameProjection_comp_tameSection p h) χ U

end JannsenWingberg.Model

namespace JannsenWingberg.Arithmetic

open ArithmeticTame SchemeTheory ProCGroups ProCGroups.ProC

private theorem card_prime_exponent_characters (p : ℕ) [Fact p.Prime]
    (A : Type*) [CommGroup A] [Finite A] (hp : ∀ a : A, a ^ p = 1) :
    Nat.card (A →* Multiplicative (ZMod p)) = Nat.card A := by
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule fun a => hp a.toMul
  let : Module.Finite (ZMod p) (Additive A) := Module.Finite.of_finite
  calc
    Nat.card (A →* Multiplicative (ZMod p)) =
        Nat.card (Additive A →+ ZMod p) := Nat.card_congr MonoidHom.toAdditiveLeft
    _ = Nat.card (Module.Dual (ZMod p) (Additive A)) :=
      Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
    _ = Nat.card (Additive A) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Subspace.dual_finrank_eq,
        ← Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive A)]
    _ = Nat.card A := Nat.card_congr Additive.toMul

private theorem card_quotient_kernelImage_le_prime (p : ℕ) [Fact p.Prime]
    (J : OpenSubgroup (TamePresentation.Carrier p))
    {E A : Type*} [Group E] [TopologicalSpace E] [CompactSpace E]
    [CommGroup A] [TopologicalSpace A] [Finite A] [DiscreteTopology A]
    (q : E →ₜ* J) (hq : Function.Surjective q)
    (f : E →ₜ* A) (hf : Function.Surjective f) (hp : ∀ a : A, a ^ p = 1) :
    Nat.card (A ⧸ q.toMonoidHom.ker.map f.toMonoidHom) ≤ p := by
  let W := q.toMonoidHom.ker.map f.toMonoidHom
  let f₀ := (ProCGroups.ContinuousMonoidHom.quotientMk W).comp f
  have hf₀ : Function.Surjective f₀ := (QuotientGroup.mk'_surjective W).comp hf
  have hker : q.toMonoidHom.ker ≤ f₀.toMonoidHom.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change QuotientGroup.mk' W (f x) = 1
    exact (QuotientGroup.eq_one_iff (f x)).mpr ⟨x, hx, rfl⟩
  let d := q.toMonoidHom.liftOfSurjective hq ⟨f₀.toMonoidHom, hker⟩
  have hd : d.comp q.toMonoidHom = f₀.toMonoidHom :=
    q.toMonoidHom.liftOfRightInverse_comp (Function.surjInv hq)
      (Function.rightInverse_surjInv hq) ⟨f₀.toMonoidHom, hker⟩
  let d₀ : J →ₜ* A ⧸ W := ⟨d, by
    apply (q.continuous_toFun.isClosedMap.isQuotientMap q.continuous_toFun hq).continuous_iff.2
    change Continuous (d.comp q.toMonoidHom)
    rw [hd]
    exact f₀.continuous_toFun⟩
  have hd₀ : Function.Surjective d₀ := by
    intro y
    obtain ⟨x, hx⟩ := hf₀ y
    exact ⟨q x, (DFunLike.congr_fun hd x).trans hx⟩
  let : DiscreteTopology (A ⧸ W) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let pull (c : A ⧸ W →* Multiplicative (ZMod p)) : J →ₜ* Multiplicative (ZMod p) :=
    (⟨c, continuous_of_discreteTopology⟩ : A ⧸ W →ₜ* _).comp d₀
  have hInjective : Function.Injective pull := by
    intro c e h
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hd₀ y
    exact DFunLike.congr_fun h x
  have hpow (y : A ⧸ W) : y ^ p = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective W y
    rw [← map_pow, hp, map_one]
  have hchars := TamePresentation.card_openSubgroup_characters p p dvd_rfl J
  let : Finite (J →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hchars]
      exact (Fact.out : p.Prime).ne_zero)
  calc
    Nat.card (A ⧸ W) = Nat.card (A ⧸ W →* Multiplicative (ZMod p)) :=
      (card_prime_exponent_characters p _ hpow).symm
    _ ≤ Nat.card (J →ₜ* Multiplicative (ZMod p)) := Nat.card_le_card_of_injective pull hInjective
    _ = p := hchars

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])

/-- In any finite exponent-`p` abelian quotient of an actual open tame preimage, the
image of original wild inertia has codimension at most one. A surjective unramified
coordinate trivial on wild inertia identifies that image with its exact kernel. -/
theorem padicWildImage_first_layer
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q)
    (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    {A : Type*} [CommGroup A] [TopologicalSpace A] [Finite A] [DiscreteTopology A]
    (hp : ∀ a : A, a ^ p = 1) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let Γ := markedPreimage π J
    let P := (padicWildSubgroup p Q).comap (Γ : Subgroup Gp).subtype
    ∀ (f : Γ →ₜ* A), Function.Surjective f →
      let W := P.map f.toMonoidHom
      Nat.card (A ⧸ W) ≤ p ∧
      ∀ (ν : A →* Multiplicative (ZMod p)), Function.Surjective ν → W ≤ ν.ker → W = ν.ker := by
  intro π Γ P f hf W
  let : CompactSpace Gp := inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp ℚ_[p] Ω))
  let : CompactSpace Γ :=
    (openNormalSubgroup_isClosed Γ).isClosedEmbedding_subtypeVal.compactSpace
  let q : Γ →ₜ* J.toOpenSubgroup :=
    ⟨(π.toMonoidHom.comp (Γ : Subgroup Gp).subtype).codRestrict
      (J : Subgroup (TamePresentation.Carrier p)) (fun x => x.2),
      (π.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  have hπ : Function.Surjective π := e.symm.surjective.comp (padicTameProjection_surjective p Q)
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, hg⟩ := hπ (t : TamePresentation.Carrier p)
    have hgΓ : g ∈ (Γ : Subgroup Gp) := by
      change π g ∈ (J : Subgroup (TamePresentation.Carrier p))
      rw [hg]
      exact t.2
    exact ⟨⟨g, hgΓ⟩, Subtype.ext hg⟩
  have hker : q.toMonoidHom.ker = P := by
    ext g
    change (q g = 1) ↔ (g : Gp) ∈ padicWildSubgroup p Q
    rw [Subtype.ext_iff]
    change e.symm (padicTameProjection p Q (g : Gp)) = 1 ↔ _
    rw [← map_one e.symm, e.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff (g : Gp)
  have hcard := card_quotient_kernelImage_le_prime p J.toOpenSubgroup q hq f hf hp
  rw [hker] at hcard
  refine ⟨hcard, ?_⟩
  intro ν hν hW
  let d := QuotientGroup.lift W ν hW
  have hd : Function.Surjective d := by
    intro y
    obtain ⟨x, hx⟩ := hν y
    exact ⟨QuotientGroup.mk' W x, hx⟩
  have hpCard : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  have hcard' : Nat.card (A ⧸ W) ≤ Nat.card (Multiplicative (ZMod p)) := by
    rw [hpCard]
    exact hcard
  have hd' : Function.Injective d := (hd.bijective_of_nat_card_le hcard').1
  apply le_antisymm hW
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  apply hd'
  exact (MonoidHom.mem_ker.mp hx).trans d.map_one.symm

end JannsenWingberg.Arithmetic

namespace JannsenWingberg.TamePresentation

open ClassFormation ProCGroups.Presentations

/-- The degree on a factorial stage divided by its actual positive Frobenius period.
It sends the marked Frobenius power to the canonical generator of the profinite integers. -/
theorem exists_stage_unramifiedDegree (q : ℕ) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    let J := stageKernel q M m
    let f := frobeniusPeriod M m
    ∃ d : J →ₜ* ZHatMul,
      (∀ t : J, zHatMulNat f (d t).toAdd = (degree q (t : Carrier q)).toAdd) ∧
      ∃ a : J, (a : Carrier q) = sigma q ^ f ∧ d a = Multiplicative.ofAdd (1 : ZHat) := by
  intro J f
  have hf : 0 < f := frobeniusPeriod_pos hM m
  let red : ZHatMul →ₜ* Multiplicative (ZMod f) :=
    ⟨(zHatReduction f hf).toAddMonoidHom.toMultiplicative,
      (zHatReduction f hf).continuous_toFun⟩
  let δ := red.comp (degree q)
  have hσ : δ (sigma q) = Multiplicative.ofAdd (1 : ZMod f) := by
    change red (degree q (sigma q)) = _
    rw [degree_sigma]
    rfl
  have hσpow : δ (sigma q) ^ f = 1 := by
    rw [hσ]
    apply Multiplicative.toAdd.injective
    change f • (1 : ZMod f) = 0
    rw [nsmul_one, ZMod.natCast_self]
  have hτpow : δ (tau q) ^ inertiaPeriod q M m = 1 := by
    change red (degree q (tau q)) ^ _ = 1
    rw [degree_tau, map_one, one_pow]
  have hJ : J ≤ δ.toMonoidHom.ker := stageKernel_le_ker δ hσpow hτpow
  have hmem (x : J) : (degree q (x : Carrier q)).toAdd ∈ (zHatMulNat f).toAddMonoidHom.range := by
    rw [zHatMulNat_range_eq_ker_reduction f hf]
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (hJ x.2))
  let g : ContinuousAddMonoidHom (Additive J) (zHatMulNat f).toAddMonoidHom.range :=
    { toFun := fun x => ⟨(degree q (x.toMul : Carrier q)).toAdd, hmem x.toMul⟩
      map_zero' := Subtype.ext (congrArg Multiplicative.toAdd (map_one (degree q)))
      map_add' := fun x y => Subtype.ext (congrArg Multiplicative.toAdd
        (map_mul (degree q) (x.toMul : Carrier q) (y.toMul : Carrier q)))
      continuous_toFun := ((degree q).continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  let d₀ := (zHatDivide f hf).comp g
  let d : J →ₜ* ZHatMul := ⟨d₀.toAddMonoidHom.toMultiplicative, d₀.continuous_toFun⟩
  let a : J := ⟨sigma q ^ f, subset_closedNormalClosure _ (Set.mem_insert _ _)⟩
  refine ⟨d, ?_, a, rfl, ?_⟩
  · intro t
    exact zHatMulNat_zHatDivide f hf (g (Additive.ofMul t))
  · have hg : g (Additive.ofMul a) = ⟨zHatMulNat f 1, ⟨1, rfl⟩⟩ := by
      apply Subtype.ext
      change (degree q (sigma q ^ f)).toAdd = f • (1 : ZHat)
      rw [map_pow, degree_sigma]
      rfl
    apply Multiplicative.toAdd.injective
    change zHatDivide f hf (g (Additive.ofMul a)) = 1
    rw [hg, zHatDivide_zHatMulNat]

/-- The normalized mod-`p` unramified coordinate on a factorial stage. -/
theorem exists_stage_unramifiedCharacter (p : ℕ) [Fact p.Prime] {M : ℕ} (hM : 0 < M) (m : ℕ) :
    let J := stageKernel p M m
    ∃ ν : J →ₜ* Multiplicative (ZMod p),
      Function.Surjective ν ∧
      (∀ t : J, degree p (t : Carrier p) = 1 → ν t = 1) ∧
      ∃ a : J, (a : Carrier p) = sigma p ^ frobeniusPeriod M m ∧
        ν a = Multiplicative.ofAdd (1 : ZMod p) := by
  intro J
  obtain ⟨d, hd, a, ha, hda⟩ := exists_stage_unramifiedDegree p hM m
  have hp : p.Prime := Fact.out
  let red : ZHatMul →ₜ* Multiplicative (ZMod p) :=
    ⟨(zHatReduction p hp.pos).toAddMonoidHom.toMultiplicative,
      (zHatReduction p hp.pos).continuous_toFun⟩
  let ν := red.comp d
  have hνa : ν a = Multiplicative.ofAdd (1 : ZMod p) := by
    change red (d a) = _
    rw [hda]
    rfl
  refine ⟨ν, ?_, ?_, a, ha, hνa⟩
  · intro y
    let n := y.toAdd.val
    refine ⟨a ^ n, ?_⟩
    rw [map_pow, hνa]
    apply Multiplicative.toAdd.injective
    change n • (1 : ZMod p) = y.toAdd
    rw [nsmul_one, ZMod.natCast_zmod_val]
  · intro x hx
    have hdx : d x = 1 := by
      apply Multiplicative.toAdd.injective
      apply zHatMulNat_injective (frobeniusPeriod_pos hM m)
      change zHatMulNat (frobeniusPeriod M m) (d x).toAdd =
        zHatMulNat (frobeniusPeriod M m) 0
      rw [hd x, hx, map_zero]
      rfl
    change red (d x) = 1
    rw [hdx, map_one]

end JannsenWingberg.TamePresentation

end
