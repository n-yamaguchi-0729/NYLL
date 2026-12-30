/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTameComparison
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.ZMod
import Nyll.EtaleFundamentalGroups.Inertia.ActualWildFieldImages
import Nyll.EtaleFundamentalGroups.Inertia.FiniteNormalizationActionDiagram
import Nyll.EtaleFundamentalGroups.Inertia.NativeAbsoluteResidueFields
import Nyll.ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.IntegralClosure
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Totient

/-!
# Cyclotomic torsion and tame marking over `ℚ_[p]`

The mod-`p` character comes from the actual action on a primitive `p`-th root.
The finite cyclotomic normalizations identify the wild-fixed `p`-power torsion
with the `p`-th roots. An inertia power twist makes a tame Frobenius lift
cyclotomically trivial while preserving its degree and conjugation relation.
-/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "Ap" => ℤ_[p]

variable {p} {ζ : SeparableClosure ℚ_[p]}

private abbrev rootField (ζ : Ωp) := IntermediateField.adjoin Kp ({ζ} : Set Ωp)

private theorem rootField_isCyclotomic {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    IsCyclotomicExtension ({n} : Set ℕ) Kp (rootField ζ) :=
  hζ.intermediateField_adjoin_isCyclotomicExtension Kp

private theorem rootField_isGalois {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    IsGalois Kp (rootField ζ) :=
  letI := rootField_isCyclotomic hζ
  IsCyclotomicExtension.isGalois {n} Kp (rootField ζ)

private theorem cyclotomic_irreducible : Irreducible (Polynomial.cyclotomic p Kp) := by
  simpa only [Nat.zero_add, pow_one] using
    AlgebraicNumberTheory.Valuations.padicCyclotomicPolynomial_irreducible_prime_pow_succ p 0

/-- The actual separable closure of `ℚ_p` contains a primitive `p`-th root of unity. -/
theorem exists_padic_primitiveRoot : ∃ ζ : Ωp, IsPrimitiveRoot ζ p :=
  letI : NeZero (p : Ωp) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ωp p

/-- The continuous mod-`p` cyclotomic character of the actual p-adic absolute Galois group. -/
def padicModCyclotomicCharacter (hζ : IsPrimitiveRoot ζ p) : Gp →ₜ* (ZMod p)ˣ := by
  let : IsCyclotomicExtension ({p} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  let : IsGalois Kp (rootField ζ) := rootField_isGalois hζ
  let : FiniteDimensional Kp (rootField ζ) :=
    IsCyclotomicExtension.finiteDimensional {p} Kp (rootField ζ)
  let e := IsCyclotomicExtension.autEquivPow (rootField ζ) (cyclotomic_irreducible (p := p))
  let r : Gp →ₜ* Gal(rootField ζ/Kp) :=
    ⟨AlgEquiv.restrictNormalHom (rootField ζ),
      InfiniteGalois.restrictNormalHom_continuous (rootField ζ)⟩
  exact (⟨e.toMonoidHom, continuous_of_discreteTopology⟩ :
    Gal(rootField ζ/Kp) →ₜ* (ZMod p)ˣ).comp r

/-- The character exponent describes the actual action on the chosen root. -/
theorem padicModCyclotomicCharacter_spec (hζ : IsPrimitiveRoot ζ p) (g : Gp) :
    g ζ = ζ ^ ((padicModCyclotomicCharacter hζ g : ZMod p).val) := by
  let : IsCyclotomicExtension ({p} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  let : IsGalois Kp (rootField ζ) := rootField_isGalois hζ
  let x : rootField ζ := ⟨ζ, IntermediateField.subset_adjoin Kp _ (Set.mem_singleton ζ)⟩
  have hx : x ^ p = 1 := Subtype.ext hζ.pow_eq_one
  have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (rootField ζ)
    (cyclotomic_irreducible (p := p)) (g.restrictNormal (rootField ζ)) hx
  have hmap := congrArg (algebraMap (rootField ζ) Ωp) h
  rw [AlgEquiv.restrictNormal_commutes, map_pow] at hmap
  exact hmap

/-- A primitive `p`-th root gives every possible mod-`p` cyclotomic exponent. -/
theorem padicModCyclotomicCharacter_surjective (hζ : IsPrimitiveRoot ζ p) :
    Function.Surjective (padicModCyclotomicCharacter hζ) := by
  let : IsCyclotomicExtension ({p} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  let : IsGalois Kp (rootField ζ) := rootField_isGalois hζ
  let e := IsCyclotomicExtension.autEquivPow (rootField ζ) (cyclotomic_irreducible (p := p))
  exact e.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (F := Kp) (K₁ := rootField ζ) Ωp)

open ArithmeticTame CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups
open AlgebraicNumberTheory.Valuations

private def finiteRootField {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    FiniteGaloisIntermediateField Kp Ωp := by
  let : IsCyclotomicExtension ({n} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  exact
    { toIntermediateField := rootField ζ
      finiteDimensional := IsCyclotomicExtension.finiteDimensional {n} Kp (rootField ζ)
      isGalois := rootField_isGalois hζ }

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier)
  [hQ : Q.IsMaximal]

include hQ in
private theorem mem_primePowerCyclotomic_lowerInertia {k : ℕ}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (g : (finiteGaloisGroupObject Kp Ωp (finiteRootField hζ)).carrier) :
    g ∈ (finiteNormalizationActionDiagram Ap Kp Ωp (finiteRootField hζ)).lowerInertia
      (finiteAbsoluteNormalizationPrime Ap Kp Ωp Q (finiteRootField hζ)) := by
  let E := finiteRootField hζ
  let L := (finiteLevelFieldAlgebra Ap Kp Ωp E).carrier
  let B := (finiteAbsoluteNormalizationAlgebra Ap Kp Ωp E).carrier
  let y : rootField ζ := ⟨ζ, IntermediateField.subset_adjoin Kp _ (Set.mem_singleton ζ)⟩
  let x : L := y
  have hx : IsPrimitiveRoot x (p ^ (k + 1)) :=
    hζ.of_map_of_injective (f := algebraMap (rootField ζ) Ωp) Subtype.val_injective
  have hgen : Algebra.adjoin Kp ({y} : Set (rootField ζ)) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_iff.mp
    apply IntermediateField.lift_injective (rootField ζ)
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  let z : B := ⟨x, padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt x hx⟩
  have hzpow : z ^ (p ^ (k + 1)) = 1 := Subtype.ext hx.pow_eq_one
  have hAlg : (inferInstance : Algebra Ap L) =
      padicCyclotomicTotallyRamifiedAlgebraPadicInt (p := p) (L := L) :=
    Algebra.algebra_ext _ _ (IsScalarTower.algebraMap_apply Ap Kp L)
  have hIC : integralClosure Ap L = Algebra.adjoin Ap ({x} : Set L) := by
    have h := padicCyclotomicTotallyRamified_integralClosure_eq_adjoin
      (p := p) (k := k) (L := L) x hx hgen
    rw [← hAlg] at h
    exact h
  have hB (b : B) : b ∈ Algebra.adjoin Ap ({z} : Set B) := by
    let i : B →ₐ[Ap] L := (integralClosure Ap L).val
    have hb : i b ∈ Algebra.adjoin Ap ({x} : Set L) := by
      rw [← hIC]
      exact b.property
    change i b ∈ Algebra.adjoin Ap ({i z} : Set L) at hb
    rw [← AlgHom.map_adjoin_singleton] at hb
    obtain ⟨c, hc, heq⟩ := hb
    exact (Subtype.val_injective heq : c = b) ▸ hc
  let R := (normalizationCommAlgCat Ap Ωp).carrier ⧸ Q
  let : CharP (IsLocalRing.ResidueField Ap) p :=
    PadicInt.residueField.toRingHom.charP PadicInt.residueField.injective p
  let : Algebra (IsLocalRing.ResidueField Ap) R := normalizationResidueFieldAlgebra Ap Ωp Q
  let : CharP R p :=
    charP_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField Ap) R).injective p
  let f : B →+* R := (Ideal.Quotient.mk Q).comp (finiteAbsoluteNormalizationRingMap Ap Kp Ωp E)
  let := finiteNormalizationOriginalAction Ap Kp Ωp E
  let a : B →+* B := MulSemiringAction.toRingHom (finiteGaloisGroupObject Kp Ωp E).carrier B g
  let a' := (finiteNormalizationGaloisGroupMap Ap Kp Ωp E).hom'.toFun g
  have hbase (b : Ap) : a (algebraMap Ap B b) = algebraMap Ap B b := by
    change (MulSemiringAction.toRingHom (finiteGaloisGroupObject Kp Ωp E).carrier B g)
      (algebraMap Ap B b) = _
    rw [finiteNormalizationOriginalAction_ringHom Ap Kp Ωp E g]
    exact a'.commutes b
  have hroot (u : B →+* R) : u z = 1 := by
    apply iterateFrobenius_inj R p (k + 1)
    rw [iterateFrobenius_def, iterateFrobenius_def, one_pow, ← map_pow, hzpow, map_one]
  have heq (b : B) : (f.comp a) b = f b := by
    refine Algebra.adjoin_induction (p := fun y _ => (f.comp a) y = f y) ?_ ?_ ?_ ?_ (hB b)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact (hroot (f.comp a)).trans (hroot f).symm
    · exact fun y => congrArg f (hbase y)
    · intro y w _ _ hy hw
      rw [map_add, map_add, hy, hw]
    · intro y w _ _ hy hw
      rw [map_mul, map_mul, hy, hw]
  intro b
  apply (finiteNormalizationActionDiagram_contraction Ap Kp Ωp E Q _).mpr
  let b' : B := b
  change finiteAbsoluteNormalizationRingMap Ap Kp Ωp E (a b' - b') ∈ Q
  rw [map_sub, ← Ideal.Quotient.eq]
  exact heq b'

include hQ in
private theorem exists_inertia_restrict_eq_primePower {k : ℕ}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (g : Gal(rootField ζ/Kp)) :
    ∃ i : (actualNormalizationInertiaGroup Ap Kp Ωp Q).carrier,
      (finiteGaloisRestrictionGroupMap Kp Ωp (finiteRootField hζ)).hom'.toFun
        (actualNormalizationInertiaElement Ap Kp Ωp Q i) = g := by
  let E := finiteRootField hζ
  have hprime : Q.IsPrime := hQ.isPrime
  exact actualNormalizationInertia_exists_finiteNative_restriction Ap Kp Ωp Q
    (hQ := hprime) E ⟨g, mem_primePowerCyclotomic_lowerInertia Q hζ g⟩

/-- The mod-`p` cyclotomic character is already surjective on the original inertia group. -/
theorem padicModCyclotomicCharacter_inertia_surjective (hζ : IsPrimitiveRoot ζ p) :
    Function.Surjective ((padicModCyclotomicCharacter hζ).comp (padicInertiaInclusion p Q)) := by
  intro u
  obtain ⟨g, hg⟩ := padicModCyclotomicCharacter_surjective hζ u
  let : IsGalois Kp (rootField ζ) := rootField_isGalois hζ
  have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa only [Nat.zero_add, pow_one] using hζ
  obtain ⟨i, hi⟩ := exists_inertia_restrict_eq_primePower Q hζ' (g.restrictNormal (rootField ζ))
  refine ⟨i, ?_⟩
  have hrestrict : (padicInertiaInclusion p Q i).restrictNormal (rootField ζ) =
      g.restrictNormal (rootField ζ) := hi
  let : IsCyclotomicExtension ({p} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  change IsCyclotomicExtension.autEquivPow (rootField ζ) (cyclotomic_irreducible (p := p))
    ((padicInertiaInclusion p Q i).restrictNormal (rootField ζ)) = u
  rw [hrestrict]
  exact hg

/-- The original wild subgroup acts trivially on the `p`-th roots of unity. -/
theorem padicWildSubgroup_le_modCyclotomicCharacter_ker (hζ : IsPrimitiveRoot ζ p) :
    padicWildSubgroup p Q ≤ (padicModCyclotomicCharacter hζ).toMonoidHom.ker := by
  let P := padicWildSubgroup p Q
  let χ := padicModCyclotomicCharacter hζ
  let f : P →* (ZMod p)ˣ := χ.toMonoidHom.comp P.subtype
  have hcont : Continuous f := χ.continuous_toFun.comp continuous_subtypeVal
  let U : OpenNormalSubgroup P :=
    { toSubgroup := f.ker
      isOpen' := (isOpen_discrete ({1} : Set (ZMod p)ˣ)).preimage hcont }
  have hpro := padicWildSubgroup_hasPGroupOpenNormalBasis p Q
  have hpgroup : IsPGroup p (P ⧸ f.ker) :=
    (hpro.quotient_mem (FiniteGroupClass.pGroup_formation p) U).2
  intro g hg
  let x : P := ⟨g, hg⟩
  let y : P ⧸ f.ker := QuotientGroup.mk' f.ker x
  obtain ⟨n, hn⟩ := hpgroup y
  let fbar := QuotientGroup.lift f.ker f (le_refl f.ker)
  have hpow : f x ^ p ^ n = 1 := by
    have h := congrArg fbar hn
    rwa [map_pow, map_one] at h
  have hcop : p.Coprime (p - 1) :=
    (Nat.coprime_self_sub_right (Nat.one_le_of_lt (Fact.out : p.Prime).pos)).mpr
      (Nat.coprime_one_right p)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  change f x = 1
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_left n)
    (orderOf_dvd_of_pow_eq_one hpow) (hcard ▸ orderOf_dvd_card (x := f x)))

/-- Every `p`-th root of unity belongs to the field fixed by original wild inertia. -/
theorem mem_padicWild_fixedField_of_pow_eq_one (hζ : ζ ^ p = 1) :
    ζ ∈ IntermediateField.fixedField (padicWildSubgroup p Q) := by
  obtain ⟨z, hz⟩ := exists_padic_primitiveRoot (p := p)
  obtain ⟨m, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hζ
  apply (IntermediateField.mem_fixedField_iff (padicWildSubgroup p Q) _).mpr
  intro g hg
  have hχ : padicModCyclotomicCharacter hz g = 1 :=
    MonoidHom.mem_ker.mp (padicWildSubgroup_le_modCyclotomicCharacter_ker Q hz hg)
  have hfix := padicModCyclotomicCharacter_spec hz g
  rw [hχ, Units.val_one, ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one] at hfix
  rw [map_pow, hfix]

/-- A primitive `p²`-th root is moved by original wild inertia. -/
theorem not_mem_padicWild_fixedField_of_isPrimitiveRoot_prime_sq
    (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    ζ ∉ IntermediateField.fixedField (padicWildSubgroup p Q) := by
  intro hfix
  let E := finiteRootField hζ
  let : IsGalois Kp (rootField ζ) := rootField_isGalois hζ
  let : FiniteDimensional Kp (rootField ζ) := E.finiteDimensional
  let : IsCyclotomicExtension ({p ^ 2} : Set ℕ) Kp (rootField ζ) := rootField_isCyclotomic hζ
  let e := IsCyclotomicExtension.autEquivPow (rootField ζ)
    (padicCyclotomicPolynomial_irreducible_prime_pow_succ p 1)
  have hcard : Nat.card Gal(rootField ζ/Kp) = p * (p - 1) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Fact.out, pow_one]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hcard.symm ▸ dvd_mul_right p (p - 1))
  obtain ⟨i, hi⟩ := exists_inertia_restrict_eq_primePower Q (k := 1) hζ g
  let : MulSemiringAction Gp (integralClosure Ap Ωp) := normalizationInertiaImageAction Ap Kp Ωp
  let : CharP (IsLocalRing.ResidueField Ap) p :=
    PadicInt.residueField.toRingHom.charP PadicInt.residueField.injective p
  let q : Ideal (integralClosure Ap Ωp) := Q
  have hi' : g ∈ (q.inertia Gp).map (AlgEquiv.restrictNormalHom E) :=
    ⟨i.val, i.property, hi⟩
  have hprimary : g ^ (p ^ 1) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hg, pow_one]
  obtain ⟨w, hw, hwg⟩ :=
    (mem_actualNormalizationWildSubgroup_field_image_iff Ap Kp Ωp Q E p g).mpr
      ⟨hi', 1, hprimary⟩
  let s := padicInertiaInclusion p Q w
  have hs : s ∈ padicWildSubgroup p Q :=
    (padicInertiaInclusion_mem_wild_iff p Q w).mpr hw
  have hsζ : s ζ = ζ := (IntermediateField.mem_fixedField_iff _ _).mp hfix s hs
  have hsg : s.restrictNormal (rootField ζ) = g := hwg
  have hg1 : g = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext Kp
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    let z : rootField ζ := ⟨ζ, IntermediateField.subset_adjoin Kp _ (Set.mem_singleton ζ)⟩
    change g z = z
    apply Subtype.ext
    exact (congrArg (fun t : Gal(rootField ζ/Kp) => (t z).val) hsg.symm).trans
      ((s.restrictNormal_commutes (rootField ζ) z).trans hsζ)
  rw [hg1, orderOf_one] at hg
  exact (Fact.out : p.Prime).ne_one hg.symm

/-- The `p`-power torsion in the actual wild-fixed field consists of the `p`-th roots. -/
theorem padicWild_fixedField_primePowerTorsion_iff :
    (ζ ∈ IntermediateField.fixedField (padicWildSubgroup p Q) ∧ ∃ n : ℕ, ζ ^ (p ^ n) = 1) ↔
      ζ ^ p = 1 := by
  refine ⟨?_, fun h =>
    ⟨mem_padicWild_fixedField_of_pow_eq_one Q h, 1, by simpa only [pow_one] using h⟩⟩
  rintro ⟨hζ, n, hn⟩
  have hp : p.Prime := Fact.out
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hn)
  by_contra h
  have hm2 : 2 ≤ m := by
    by_contra! hm2
    have hdiv : orderOf ζ ∣ p := by
      rw [hm]
      simpa only [pow_one] using Nat.pow_dvd_pow p (show m ≤ 1 by omega)
    exact h (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  have hprim : IsPrimitiveRoot ζ (p ^ m) := IsPrimitiveRoot.iff_orderOf.mpr hm
  have hdiv : p ^ (m - 2) ∣ p ^ m := Nat.pow_dvd_pow p (Nat.sub_le _ _)
  have hpow := hprim.pow_of_dvd (pow_ne_zero _ hp.ne_zero) hdiv
  rw [Nat.pow_div (Nat.sub_le _ _) hp.pos, show m - (m - 2) = 2 by omega] at hpow
  exact not_mem_padicWild_fixedField_of_isPrimitiveRoot_prime_sq Q hpow (pow_mem hζ (p ^ (m - 2)))

/-- The mod-`p` cyclotomic character descends to the actual tame quotient. -/
def padicTameModCyclotomicCharacter (hζ : IsPrimitiveRoot ζ p) :
    PadicTameQuotient p Q →ₜ* (ZMod p)ˣ :=
  ProCGroups.QuotientGroup.liftₜ (padicWildSubgroup p Q) (padicModCyclotomicCharacter hζ)
    (padicWildSubgroup_le_modCyclotomicCharacter_ker Q hζ)

/-- The tame character agrees with the original Galois action on representatives. -/
@[simp] theorem padicTameModCyclotomicCharacter_projection (hζ : IsPrimitiveRoot ζ p)
    (g : Gp) :
    padicTameModCyclotomicCharacter Q hζ (padicTameProjection p Q g) =
      padicModCyclotomicCharacter hζ g := by
  rw [padicTameModCyclotomicCharacter]
  exact ProCGroups.QuotientGroup.liftₜ_apply_mk _ _ _ g

/-- The restriction of the tame character to actual tame inertia is onto. -/
theorem padicTameModCyclotomicCharacter_inertia_surjective (hζ : IsPrimitiveRoot ζ p) :
    Function.Surjective ((padicTameModCyclotomicCharacter Q hζ).comp (padicTameInertia p Q)) := by
  intro u
  obtain ⟨i, hi⟩ := padicModCyclotomicCharacter_inertia_surjective Q hζ u
  refine ⟨(actualTameQuotientProjection Ap Kp Ωp Q).hom' i, ?_⟩
  change padicTameModCyclotomicCharacter Q hζ
    (padicTameInertia p Q ((actualTameQuotientProjection Ap Kp Ωp Q).hom' i)) = u
  rw [padicTameInertia_projection, padicTameModCyclotomicCharacter_projection]
  exact hi

/-- An inertia power twist makes a degree-preserving Frobenius lift cyclotomically trivial. -/
theorem exists_cyclotomically_trivial_frobenius
    {G D C : Type*} [Group G] [Group D] [Group C]
    (degree : G →* D) (χ : G →* C) (σ τ : G) (q : ℕ)
    (hdegree : degree τ = 1) (hconj : σ * τ * σ⁻¹ = τ ^ q)
    (hχ : Function.Surjective (fun n : ℤ => χ τ ^ n)) :
    ∃ n : ℤ, degree (τ ^ n * σ) = degree σ ∧ χ (τ ^ n * σ) = 1 ∧
      (τ ^ n * σ) * τ * (τ ^ n * σ)⁻¹ = τ ^ q := by
  obtain ⟨n, hn⟩ := hχ (χ σ)⁻¹
  change χ τ ^ n = (χ σ)⁻¹ at hn
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [map_mul, map_zpow, hdegree, one_zpow, one_mul]
  · rw [map_mul, map_zpow, hn, inv_mul_cancel]
  · calc
      (τ ^ n * σ) * τ * (τ ^ n * σ)⁻¹ = τ ^ n * (σ * τ * σ⁻¹) * (τ ^ n)⁻¹ := by
        rw [mul_inv_rev]
        simp only [mul_assoc]
      _ = τ ^ q := by
        rw [hconj, (((Commute.refl τ).zpow_left n).pow_right q).eq, mul_inv_cancel_right]

/-- The actual tame marking admits a cyclotomically trivial arithmetic Frobenius lift.
The inertia generator retains its full mod-`p` cyclotomic order. -/
theorem exists_padic_cyclotomic_marking (hζ : IsPrimitiveRoot ζ p) :
    ∃ σ : PadicTameQuotient p Q,
      padicTameDegree p Q σ = Multiplicative.ofAdd (1 : ClassFormation.ZHat) ∧
      padicTameModCyclotomicCharacter Q hζ σ = 1 ∧
      orderOf (padicTameModCyclotomicCharacter Q hζ (markedInertia p Q)) = p - 1 ∧
      σ * markedInertia p Q * σ⁻¹ = (markedInertia p Q) ^ p := by
  let τ := markedInertia p Q
  let χ := padicTameModCyclotomicCharacter Q hζ
  have hsurj : Function.Surjective (fun n : ℤ => χ τ ^ n) := by
    intro u
    obtain ⟨i, hi⟩ := padicTameModCyclotomicCharacter_inertia_surjective Q hζ u
    let y := padicTameInertia p Q i
    have hy : y ∈ closure (Subgroup.zpowers τ : Set (PadicTameQuotient p Q)) := by
      change y ∈ TamePresentation.ClosedCyclic (markedInertia p Q)
      rw [markedInertia_range]
      exact ⟨i, rfl⟩
    have h := mem_closure_image χ.continuous_toFun.continuousAt hy
    rw [closure_discrete] at h
    obtain ⟨z, hz, hzy⟩ := h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨n, (map_zpow χ τ n).symm.trans (hzy.trans hi)⟩
  have hτdegree : padicTameDegree p Q τ = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [padicTameDegree_ker, ← markedInertia_range]
    exact subset_closure (Subgroup.mem_zpowers τ)
  have horder : orderOf (χ τ) = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hsurj, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  obtain ⟨n, hdegree, hχ, hconj⟩ := exists_cyclotomically_trivial_frobenius
    (padicTameDegree p Q).toMonoidHom χ.toMonoidHom (markedFrobenius p Q) τ p
    hτdegree (tameRelation p Q) hsurj
  exact ⟨τ ^ n * markedFrobenius p Q, hdegree.trans (markedFrobenius_degree p Q),
    hχ, horder, hconj⟩

end JannsenWingberg.CyclotomicMarking
