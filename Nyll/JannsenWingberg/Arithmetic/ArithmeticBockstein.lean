/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedPerfectCup
public import Nyll.JannsenWingberg.Cohomology.TwistedBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralTwistedBockstein
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicSection
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicOrientation
import Nyll.GaloisCohomology.Kummer.Concrete.CyclotomicOpenCocycleLifting
import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit

/-! # The Bockstein on actual arithmetic tame preimages -/

public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory SchemeTheory
open scoped Topology

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

noncomputable section

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "R" => ZMod (p ^ 2)
local notation "T" => TamePresentation.Carrier p
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)

local instance arithmeticBocksteinAbsoluteIsTopologicalGroup (L : Type*) [Field L] :
    IsTopologicalGroup Gal(SeparableClosure L/L) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp L (SeparableClosure L)))

local instance arithmeticBocksteinOpenIsTopologicalGroup (L : Type*) [Field L]
    (U : OpenSubgroup Gal(SeparableClosure L/L)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

local instance (U : OpenNormalSubgroup Gp) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toOpenSubgroup)

local instance arithmeticBocksteinAbsoluteLocallyCompactSpace (L : Type*) [Field L] :
    LocallyCompactSpace Gal(SeparableClosure L/L) :=
  ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact L

local instance arithmeticBocksteinOpenLocallyCompactSpace (L : Type*) [Field L]
    (U : OpenSubgroup Gal(SeparableClosure L/L)) : LocallyCompactSpace U :=
  U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace

local instance (U : OpenNormalSubgroup Gp) : LocallyCompactSpace U :=
  inferInstanceAs (LocallyCompactSpace U.toOpenSubgroup)

private theorem cyclotomicPow_two {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2)) (g : Gp) :
    ((cyclotomicCharacter Ωp p g.toRingEquiv : ℤ_[p]).toZModPow 2) =
      (padicPrimeSquareCyclotomicCharacter hζ g : R) := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p : Ωp) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (cyclotomicCharacter.spec p g.toRingEquiv ζ hζ.pow_eq_one).symm.trans
    (padicPrimeSquareCyclotomicCharacter_spec hζ g)

private theorem cyclotomicPow_one {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) {g : Gp}
    (hg : padicModCyclotomicCharacter hζ g = 1) :
    ((cyclotomicCharacter Ωp p g.toRingEquiv : ℤ_[p]).toZModPow 1) = 1 := by
  let : NeZero (p : Ωp) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let y := ((cyclotomicCharacter Ωp p g.toRingEquiv : ℤ_[p]).toZModPow 1)
  have hp : p.Prime := Fact.out
  have hζ' : IsPrimitiveRoot ζ (p ^ 1) := by simpa only [pow_one] using hζ
  change y = 1
  apply ZMod.val_injective
  apply hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_one'' (by simpa only [pow_one] using hp.ne_one)]
  calc
    _ = g ζ := (cyclotomicCharacter.spec p g.toRingEquiv ζ hζ'.pow_eq_one).symm
    _ = ζ ^ 1 := by
      rw [padicModCyclotomicCharacter_spec hζ g, hg, Units.val_one, ZMod.val_one'' hp.ne_one]

private theorem exists_principalUnitCharacter (U : OpenSubgroup Gp)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hU : ∀ g : U, padicModCyclotomicCharacter (primitiveRoot_of_primeSquare hζ) g.val = 1) :
    ∃ θ : ContinuousH1ZMod (p := p) (G := U), ∀ g : U,
      (padicPrimeSquareCyclotomicCharacter hζ g.val : R) =
        1 + modPSquareInclusion p (θ (Additive.ofMul g)) := by
  classical
  let χ := padicPrimeSquareCyclotomicCharacter hζ
  let j := modPSquareInclusion p
  let red := modPSquareReduction p
  let k : Rˣ → ZMod p := fun u =>
    if h : ∃ x, j x = (u : R) - 1 then h.choose else 0
  have hred (g : U) : red (χ g.val : R) = 1 := by
    have h := (padicPrimeSquareCyclotomicCharacter_reduce hζ g.val).trans (hU g)
    exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
  have hk (g : U) : j (k (χ g.val)) = (χ g.val : R) - 1 := by
    have hz : (χ g.val : R) - 1 ∈ red.toAddMonoidHom.ker := by
      apply AddMonoidHom.mem_ker.mpr
      exact (map_sub red _ _).trans (by rw [hred, map_one, sub_self])
    rw [modPSquareReduction_ker p] at hz
    have h : ∃ x, j x = (χ g.val : R) - 1 := hz
    exact (congrArg j (dite_eq_left h)).trans h.choose_spec
  have hχ (g : U) : (χ g.val : R) = 1 + j (k (χ g.val)) := by
    rw [hk]
    abel
  let θ : ContinuousH1ZMod (p := p) (G := U) :=
    { toFun := fun g => k (χ g.toMul.val)
      map_zero' := by
        apply modPSquareInclusion_injective p
        change j (k (χ (1 : Gp))) = j 0
        rw [show j (k (χ (1 : Gp))) = (χ (1 : Gp) : R) - 1 from hk (1 : U),
          map_one, Units.val_one, sub_self, map_zero]
      map_add' := fun x y => by
        let g : U := x.toMul
        let h : U := y.toMul
        apply modPSquareInclusion_injective p
        change j (k (χ (g * h).val)) = j (k (χ g.val) + k (χ h.val))
        rw [hk (g * h), map_add j, hk g, hk h]
        change (χ (g.val * h.val) : R) - 1 = _
        rw [map_mul, Units.val_mul, hχ g, add_mul, one_mul, modPSquareInclusion_mul, hred h]
        rw [mul_one, hk g]
        abel
      continuous_toFun := (continuous_of_discreteTopology : Continuous k).comp
        (χ.continuous_toFun.comp continuous_subtypeVal) }
  exact ⟨θ, hχ⟩

/-- On an actual open Galois subgroup with trivial mod-`p` cyclotomic action, the
ordinary mod-`p` Bockstein equals cup with the negative prime-square cyclotomic character. -/
theorem exists_padic_openBocksteinCharacter (U : OpenSubgroup Gp)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hU : ∀ g : U, padicModCyclotomicCharacter (primitiveRoot_of_primeSquare hζ) g.val = 1) :
    ∃ θ : ContinuousH1ZMod (p := p) (G := U),
      (∀ g : U, (padicPrimeSquareCyclotomicCharacter hζ g.val : R) =
        1 + modPSquareInclusion p (θ (Additive.ofMul g))) ∧
      ∀ a : ContinuousH1ZMod (p := p) (G := U),
        modPBockstein p a = -continuousH1CupProductLifted (p := p) (G := U) θ a := by
  obtain ⟨θ, hθ⟩ := exists_principalUnitCharacter U hζ hU
  refine ⟨θ, hθ, fun a => ?_⟩
  let : NeZero (p : Ωp) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let e := ZMod.ringEquivCongr (pow_one p)
  let c : U → ZMod (p ^ 1) := fun g => e.symm (a (Additive.ofMul g))
  have hc (g h : U) : c (g * h) = c g +
      ((cyclotomicCharacter Ωp p g.val.toRingEquiv : ℤ_[p]).toZModPow 1) * c h := by
    rw [cyclotomicPow_one (primitiveRoot_of_primeSquare hζ) (hU g), one_mul]
    exact (congrArg e.symm (map_add a (Additive.ofMul g) (Additive.ofMul h))).trans
      (map_add e.symm _ _)
  have hclc : IsLocallyConstant c := (IsLocallyConstant.iff_continuous c).mpr
    ((continuous_of_discreteTopology : Continuous e.symm).comp a.continuous_toFun)
  obtain ⟨d, hdlc, hd, hred⟩ := exists_cyclotomic_cocycle_lift_open p U 1 c hc hclc
  let f : C(U, R) := ⟨d, hdlc.continuous⟩
  have hcomp : e.toRingHom.comp (ZMod.castHom (pow_dvd_pow p (by decide : 1 ≤ 1 + 1))
      (ZMod (p ^ 1))) = modPSquareReduction p := by
    exact RingHom.ext_zmod _ _
  apply modPBockstein_eq_neg_cup_of_crossedLift p θ a f
  · intro g
    change modPSquareReduction p (d g) = a (Additive.ofMul g)
    rw [← hcomp]
    exact e.toEquiv.eq_symm_apply.mp (hred g)
  · intro g h
    change d (g * h) = d g + (1 + modPSquareInclusion p (θ (Additive.ofMul g))) * d h
    rw [hd g h, cyclotomicPow_two hζ, hθ]

private theorem scalarizedBockstein_eq_cup_right
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (tr : continuousCohomologyZModPLifted p G 2 ≃+ ZMod p)
    (b : ContinuousH1ZMod (p := p) (G := G) ≃ₗ[ZMod p]
      (ContinuousH1ZMod (p := p) (G := G) →ₗ[ZMod p] ZMod p))
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := G) x y))
    (halt : ∀ x, b x x = 0) (θ : ContinuousH1ZMod (p := p) (G := G))
    (hB : ∀ a, modPBockstein p a = -continuousH1CupProductLifted (p := p) (G := G) θ a) :
    ∀ a, tr (modPBockstein p a) = b a θ := by
  intro a
  have hskew := halt (a + θ)
  rw [map_add b, LinearMap.add_apply, map_add (b a), map_add (b θ), halt a, halt θ,
    zero_add, add_zero]
    at hskew
  rw [hB, map_neg, ← hb]
  exact (eq_neg_of_add_eq_zero_left hskew).symm

private theorem bockstein_surjective_of_perfectCup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (tr : continuousCohomologyZModPLifted p G 2 ≃+ ZMod p)
    (b : ContinuousH1ZMod (p := p) (G := G) ≃ₗ[ZMod p]
      (ContinuousH1ZMod (p := p) (G := G) →ₗ[ZMod p] ZMod p))
    (halt : ∀ x, b x x = 0) (θ : ContinuousH1ZMod (p := p) (G := G)) (hθne : θ ≠ 0)
    (hTrace : ∀ a, tr (modPBockstein p a) = b a θ) :
    Function.Surjective (modPBockstein (G := G) p) := by
  intro z
  obtain ⟨a, ha⟩ : ∃ a, b a θ ≠ 0 := by
    by_contra! hv
    apply hθne
    apply b.injective
    apply LinearMap.ext
    intro a
    rw [map_zero, LinearMap.zero_apply]
    have hs := halt (θ + a)
    rw [map_add b, LinearMap.add_apply, map_add (b θ), map_add (b a), halt θ, halt a, hv a]
      at hs
    simpa only [zero_add, add_zero] using hs
  refine ⟨(tr z * (b a θ)⁻¹) • a, tr.injective ?_⟩
  rw [hTrace, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private theorem exists_primeSquare_orientation_in_preimage (Q : Ideal N) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) (J : OpenNormalSubgroup T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    let π := (ContinuousMonoidHom.ofClass e.symm).comp (padicTameProjection p Q)
    ∃ x : (markedPreimage π J : Subgroup Gp),
      (padicPrimeSquareCyclotomicCharacter hζ x.val : R) = 1 - (p : R) := by
  intro π
  obtain ⟨g, hg⟩ := exists_padicWildCyclotomicOrientation_eq_one_sub Q hζ
  have hπ : π (g : Gp) = 1 := by
    change e.symm (padicTameProjection p Q (g : Gp)) = 1
    rw [show padicTameProjection p Q (g : Gp) = 1 from (QuotientGroup.eq_one_iff _).mpr g.property,
      map_one]
  refine ⟨⟨g.val, ?_⟩, hg⟩
  change π (g : Gp) ∈ J.toSubgroup
  rw [hπ]
  exact J.one_mem

/-- On the marked arithmetic preimage the prime-square cyclotomic character
is the nonzero vector representing the ordinary Bockstein under the local cup form. -/
theorem exists_padic_markedPrimitiveBockstein
    (hp2 : p ≠ 2) (Q : Ideal N) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q
      (primitiveRoot_of_primeSquare hζ)).comp
        (ContinuousMonoidHom.ofClass e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.ofClass e.symm).comp (padicTameProjection p Q)
    let Γ := (markedPreimage π J : Subgroup Gp)
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    ∃ (tr : continuousCohomologyZModPLifted p Γ 2 ≃+ ZMod p)
      (b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p)) (θ : H),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := Γ) x y)) ∧
      (∀ x, b x x = 0) ∧
      (∀ g : Γ, (padicPrimeSquareCyclotomicCharacter hζ g.val : R) =
        1 + modPSquareInclusion p (θ (Additive.ofMul g))) ∧
      (∀ a, tr (modPBockstein p a) = b a θ) ∧
      θ ≠ 0 ∧ Function.Surjective (modPBockstein (G := Γ) p) := by
  intro π Γ H
  let U := (markedPreimage π J).toOpenSubgroup
  let : LocallyCompactSpace Γ := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hU (g : U) : padicModCyclotomicCharacter (primitiveRoot_of_primeSquare hζ) g.val = 1 := by
    have hg : π (g : Gp) ∈ J.toSubgroup := g.property
    have hχ := MonoidHom.mem_ker.mp (hJ hg)
    change padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ)
      (e (e.symm (padicTameProjection p Q g.val))) = 1 at hχ
    rwa [e.apply_symm_apply, padicTameModCyclotomicCharacter_projection] at hχ
  obtain ⟨θ, hθ, hB⟩ := exists_padic_openBocksteinCharacter U hζ hU
  obtain ⟨tr, b, hb, halt⟩ := exists_padic_markedPerfectCup p hp2 Q e
    (primitiveRoot_of_primeSquare hζ) J hJ
  have hTrace : ∀ a, tr (modPBockstein p a) = b a θ :=
    scalarizedBockstein_eq_cup_right (G := Γ) tr b hb halt θ hB
  have hθne : θ ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_primeSquare_orientation_in_preimage Q e J hζ
    have hj : modPSquareInclusion p 1 = (p : R) := by
      simpa only [Nat.cast_one, mul_one] using modPSquareInclusion_natCast p 1
    have hθx : θ (Additive.ofMul x) = -1 := by
      apply modPSquareInclusion_injective p
      rw [map_neg, hj]
      exact add_left_cancel ((hθ x).symm.trans (hx.trans (sub_eq_add_neg _ _)))
    intro hz
    rw [hz] at hθx
    exact (neg_ne_zero.mpr one_ne_zero) hθx.symm
  have hsurj : Function.Surjective (modPBockstein (G := Γ) p) :=
    bockstein_surjective_of_perfectCup (G := Γ) tr b halt θ hθne hTrace
  exact ⟨tr, b, θ, hb, halt, hθ, hTrace, hθne, hsurj⟩

private theorem exists_integralPrincipalUnitCharacter (n : ℕ+)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →* ZMod ((n : ℕ) ^ 2)) (hContinuous : Continuous χ)
    (hReduction : ∀ g, integralSquareReduction n (χ g) = 1) :
    ∃ θ : ContinuousH1ZMod (p := (n : ℕ)) (G := G), ∀ g : G,
      χ g = 1 + integralSquareInclusion n (θ (Additive.ofMul g)) := by
  classical
  let j := integralSquareInclusion n
  let red := integralSquareReduction n
  let k : ZMod ((n : ℕ) ^ 2) → ZMod (n : ℕ) := fun u =>
    if h : ∃ x, j x = u - 1 then h.choose else 0
  have hk (g : G) : j (k (χ g)) = χ g - 1 := by
    have hz : χ g - 1 ∈ red.toAddMonoidHom.ker := by
      apply AddMonoidHom.mem_ker.mpr
      exact (map_sub red _ _).trans (by rw [hReduction, map_one, sub_self])
    rw [integralSquareReduction_ker n] at hz
    have h : ∃ x, j x = χ g - 1 := hz
    exact (congrArg j (dite_eq_left h)).trans h.choose_spec
  have hχ (g : G) : χ g = 1 + j (k (χ g)) := by
    rw [hk]
    abel
  let θ : ContinuousH1ZMod (p := (n : ℕ)) (G := G) :=
    { toFun := fun g => k (χ g.toMul)
      map_zero' := by
        apply integralSquareInclusion_injective n
        change j (k (χ 1)) = j 0
        rw [hk, map_one, sub_self, map_zero]
      map_add' := fun x y => by
        let g : G := x.toMul
        let h : G := y.toMul
        apply integralSquareInclusion_injective n
        change j (k (χ (g * h))) = j (k (χ g) + k (χ h))
        rw [hk, map_add j, hk g, hk h, map_mul, hχ g, add_mul,
          one_mul, integralSquareInclusion_mul, hReduction h, mul_one, hk g]
        abel
      continuous_toFun := (continuous_of_discreteTopology : Continuous k).comp hContinuous }
  exact ⟨θ, hχ⟩

/-- On an actual open absolute Galois subgroup fixing a primitive p^s-th root,
the ordinary p^s-Bockstein is cup with the negative actual cyclotomic increment.
Hilbert 90 constructs the required p^(2s)-valued crossed lift of every character.
The same increment is invariant under every ambient conjugation remaining in
the subgroup, so in particular under the ambient action on a normal subgroup. -/
theorem exists_openIntegralBocksteinCharacter
    (K : Type*) [Field K] [CharZero K] (s : ℕ) (hs : 0 < s)
    (U : OpenSubgroup Gal(SeparableClosure K/K))
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) ζ = ζ) :
    let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
    let e : ZMod (p ^ (s + s)) ≃+* ZMod ((n : ℕ) ^ 2) :=
      ZMod.ringEquivCongr (show p ^ (s + s) = (n : ℕ) ^ 2 from by
        change p ^ (s + s) = (p ^ s) ^ 2
        rw [pow_add, pow_two])
    ∃ θ : ContinuousH1ZMod (p := p ^ s) (G := U),
      (∀ g : U,
        e (PadicInt.toZModPow (s + s)
          (cyclotomicCharacter (SeparableClosure K) p g.val.toRingEquiv : PadicInt p)) =
          1 + integralSquareInclusion n (θ (Additive.ofMul g))) ∧
      (∀ a : ContinuousH1ZMod (p := p ^ s) (G := U),
        integralBockstein n a = -continuousH1CupProductLifted (p := p ^ s) (G := U) θ a) ∧
      ∀ (σ : Gal(SeparableClosure K/K)) (g : U)
        (hConj : σ * g.val * σ⁻¹ ∈ U.toSubgroup),
        θ (Additive.ofMul ⟨σ * g.val * σ⁻¹, hConj⟩) = θ (Additive.ofMul g) := by
  intro n e
  let Ω := SeparableClosure K
  let Γ := Gal(Ω/K)
  let : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : LocallyCompactSpace Γ :=
    ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact K
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let χPadic : Γ →* (PadicInt p)ˣ :=
    (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut Γ Ω)
  let χFull : Γ →* ZMod ((p ^ s) ^ 2) :=
    e.toMonoidHom.comp ((PadicInt.toZModPow (s + s)).toMonoidHom.comp
      ((Units.coeHom (PadicInt p)).comp χPadic))
  let χ : U →* ZMod ((p ^ s) ^ 2) := χFull.comp U.toSubgroup.subtype
  have hContinuous : Continuous χ :=
    (continuous_of_discreteTopology : Continuous e).comp
      ((PadicInt.continuous_toZModPow (p := p) (s + s)).comp
        (Units.continuous_val.comp
          ((cyclotomicCharacter.continuous p K Ω).comp continuous_subtypeVal)))
  have hFirst (g : U) :
      (cyclotomicCharacter Ω p g.val.toRingEquiv : PadicInt p).toZModPow s = 1 := by
    apply ZMod.val_injective (p ^ s)
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [ZMod.val_one'' (ne_of_gt (one_lt_pow (Fact.out : p.Prime).one_lt hs.ne'))]
    exact (cyclotomicCharacter.spec p g.val.toRingEquiv ζ hζ.pow_eq_one).symm.trans
      ((hFixed g).trans (pow_one ζ).symm)
  have hComp : (integralSquareReduction n).comp e.toRingHom =
      ZMod.castHom (pow_dvd_pow p (by omega : s ≤ s + s)) (ZMod (p ^ s)) :=
    RingHom.ext_zmod _ _
  have hReduction (g : U) : integralSquareReduction n (χ g) = 1 := by
    change ((integralSquareReduction n).comp e.toRingHom)
      ((cyclotomicCharacter Ω p g.val.toRingEquiv : PadicInt p).toZModPow (s + s)) = 1
    rw [hComp]
    have h := DFunLike.congr_fun
      (PadicInt.zmod_cast_comp_toZModPow (p := p) s (s + s) (by omega))
      (cyclotomicCharacter Ω p g.val.toRingEquiv : PadicInt p)
    exact h.trans (hFirst g)
  obtain ⟨θ, hθ⟩ := exists_integralPrincipalUnitCharacter n χ hContinuous hReduction
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro a
    let c : U → ZMod (p ^ s) := fun g => a (Additive.ofMul g)
    have hc (g h : U) : c (g * h) = c g +
        (cyclotomicCharacter Ω p g.val.toRingEquiv : PadicInt p).toZModPow s * c h := by
      rw [hFirst, one_mul]
      exact map_add a (Additive.ofMul g) (Additive.ofMul h)
    have hclc : IsLocallyConstant c :=
      (IsLocallyConstant.iff_continuous c).mpr a.continuous_toFun
    obtain ⟨d, hdlc, hd, hred⟩ := exists_cyclotomic_power_cocycle_lift_open p U s s c hc hclc
    let f : C(U, ZMod ((p ^ s) ^ 2)) :=
      ⟨fun g => e (d g), (continuous_of_discreteTopology : Continuous e).comp hdlc.continuous⟩
    apply integralBockstein_eq_neg_cup_of_crossedLift n θ a f
    · intro g
      change ((integralSquareReduction n).comp e.toRingHom) (d g) = a (Additive.ofMul g)
      rw [hComp]
      exact hred g
    · intro g h
      change e (d (g * h)) = e (d g) +
        (1 + integralSquareInclusion n (θ (Additive.ofMul g))) * e (d h)
      rw [hd, map_add, map_mul, ← hθ g]
      rfl
  · intro σ g hConj
    let g' : U := ⟨σ * g.val * σ⁻¹, hConj⟩
    have hχ : χ g' = χ g := by
      change χFull (σ * g.val * σ⁻¹) = χFull g.val
      calc
        _ = χFull g.val * (χFull σ * χFull σ⁻¹) := by
          rw [map_mul, map_mul]
          ac_rfl
        _ = χFull g.val * χFull (σ * σ⁻¹) := by rw [map_mul]
        _ = χFull g.val := by rw [mul_inv_cancel, map_one, mul_one]
    apply integralSquareInclusion_injective n
    exact add_left_cancel ((hθ g').symm.trans (hχ.trans (hθ g)))

/-- The same Bockstein character is the increment of the action on the supplied
square root. An actual element with action `1 - p^s` therefore has value `-1`
under this character, directly from the integral orientation. -/
theorem exists_openIntegralRootBocksteinCharacter
    (K : Type*) [Field K] [CharZero K] (s : ℕ) (hs : 0 < s)
    (U : OpenSubgroup Gal(SeparableClosure K/K))
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (p ^ s)) = ζ ^ (p ^ s)) :
    let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
    ∃ θ : ContinuousH1ZMod (p := p ^ s) (G := U),
      (∀ g : U, (hζ.autToPow K g.val : ZMod ((p ^ s) ^ 2)) =
        (1 : ZMod ((n : ℕ) ^ 2)) + integralSquareInclusion n (θ (Additive.ofMul g))) ∧
      (∀ a : ContinuousH1ZMod (p := p ^ s) (G := U),
        integralBockstein n a = -continuousH1CupProductLifted (p := p ^ s) (G := U) θ a) ∧
      (∀ (σ : Gal(SeparableClosure K/K)) (g : U)
        (hConj : σ * g.val * σ⁻¹ ∈ U.toSubgroup),
        θ (Additive.ofMul ⟨σ * g.val * σ⁻¹, hConj⟩) = θ (Additive.ofMul g)) ∧
      ∀ g : U, (hζ.autToPow K g.val : ZMod ((p ^ s) ^ 2)) =
          1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2)) → θ (Additive.ofMul g) = -1 := by
  intro n
  let Ω := SeparableClosure K
  let : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hζ₁ : IsPrimitiveRoot (ζ ^ (p ^ s)) (p ^ s) :=
    IsPrimitiveRoot.pow (pow_pos n.pos 2) hζ (pow_two (p ^ s))
  obtain ⟨θ, hθ, hBock, hInvariant⟩ :=
    exists_openIntegralBocksteinCharacter K s hs U hζ₁ hFixed
  have hPow : p ^ (s + s) = (p ^ s) ^ 2 := by rw [pow_add, pow_two]
  let e : ZMod (p ^ (s + s)) ≃+* ZMod ((p ^ s) ^ 2) := ZMod.ringEquivCongr hPow
  have hχ (g : U) :
      e ((cyclotomicCharacter Ω p g.val.toRingEquiv : PadicInt p).toZModPow (s + s)) =
        (hζ.autToPow K g.val : ZMod ((p ^ s) ^ 2)) := by
    apply ZMod.val_injective
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [ZMod.ringEquivCongr_val]
    have hRoot : ζ ^ (p ^ (s + s)) = 1 := by rw [hPow, hζ.pow_eq_one]
    exact (cyclotomicCharacter.spec p g.val.toRingEquiv ζ hRoot).symm.trans
      (hζ.autToPow_spec K g.val).symm
  have hθRoot (g : U) : (hζ.autToPow K g.val : ZMod ((p ^ s) ^ 2)) =
      (1 : ZMod ((n : ℕ) ^ 2)) + integralSquareInclusion n (θ (Additive.ofMul g)) :=
    (hχ g).symm.trans (hθ g)
  refine ⟨θ, hθRoot, hBock, hInvariant, ?_⟩
  intro g hg
  have hOne : integralSquareInclusion n (1 : ZMod (n : ℕ)) =
      ((n : ℕ) : ZMod ((n : ℕ) ^ 2)) := by
    simpa only [Nat.cast_one, Nat.mul_one] using integralSquareInclusion_natCast n 1
  have hSum : (1 : ZMod ((n : ℕ) ^ 2)) +
      integralSquareInclusion n (θ (Additive.ofMul g)) =
      1 + -((n : ℕ) : ZMod ((n : ℕ) ^ 2)) :=
    (hθRoot g).symm.trans (hg.trans (sub_eq_add_neg _ _))
  have hValue : integralSquareInclusion n (θ (Additive.ofMul g)) =
      -((n : ℕ) : ZMod ((n : ℕ) ^ 2)) := by
    have h := congrArg (fun x : ZMod ((n : ℕ) ^ 2) => (-1 : ZMod ((n : ℕ) ^ 2)) + x) hSum
    simpa only [← add_assoc, neg_add_cancel, zero_add] using h
  apply integralSquareInclusion_injective n
  exact hValue.trans ((congrArg Neg.neg hOne).symm.trans
    ((integralSquareInclusion n).map_neg 1).symm)

end

end JannsenWingberg.Arithmetic
