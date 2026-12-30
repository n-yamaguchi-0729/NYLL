/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
public import Mathlib.Data.ZMod.Units
import Nyll.ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.EisensteinPolynomial
import Mathlib.Data.Nat.Totient

/-!
# Prescribed finite cyclotomic action over the tame quotient

The wild image on the actual `p²`-th roots is the kernel of reduction modulo `p`.
The equalizer of the actual cyclotomic action and a prescribed tame character
therefore still maps onto the tame quotient.
-/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "reduce" => ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))

variable {ζ : SeparableClosure ℚ_[p]}

private abbrev primeSquareField (ζ : Ωp) := IntermediateField.adjoin Kp ({ζ} : Set Ωp)

private theorem primeSquareField_isCyclotomic (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    IsCyclotomicExtension ({p ^ 2} : Set ℕ) Kp (primeSquareField ζ) :=
  hζ.intermediateField_adjoin_isCyclotomicExtension Kp

private theorem primeSquareField_isGalois (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    IsGalois Kp (primeSquareField ζ) :=
  letI := primeSquareField_isCyclotomic hζ
  IsCyclotomicExtension.isGalois {p ^ 2} Kp (primeSquareField ζ)

private theorem primeSquare_cyclotomic_irreducible :
    Irreducible (Polynomial.cyclotomic (p ^ 2) Kp) :=
  AlgebraicNumberTheory.Valuations.padicCyclotomicPolynomial_irreducible_prime_pow_succ p 1

/-- The continuous cyclotomic character on the actual `p²`-th roots over `ℚ_p`. -/
def padicPrimeSquareCyclotomicCharacter (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    Gp →ₜ* (ZMod (p ^ 2))ˣ := by
  let : IsCyclotomicExtension ({p ^ 2} : Set ℕ) Kp (primeSquareField ζ) :=
    primeSquareField_isCyclotomic hζ
  let : IsGalois Kp (primeSquareField ζ) := primeSquareField_isGalois hζ
  let : FiniteDimensional Kp (primeSquareField ζ) :=
    IsCyclotomicExtension.finiteDimensional {p ^ 2} Kp (primeSquareField ζ)
  let e := IsCyclotomicExtension.autEquivPow (primeSquareField ζ)
    (primeSquare_cyclotomic_irreducible (p := p))
  let r : Gp →ₜ* Gal(primeSquareField ζ/Kp) :=
    ⟨AlgEquiv.restrictNormalHom (primeSquareField ζ),
      InfiniteGalois.restrictNormalHom_continuous (primeSquareField ζ)⟩
  exact (⟨e.toMonoidHom, continuous_of_discreteTopology⟩ :
    Gal(primeSquareField ζ/Kp) →ₜ* (ZMod (p ^ 2))ˣ).comp r

/-- The finite character gives the exponent of the actual Galois action on the primitive root. -/
theorem padicPrimeSquareCyclotomicCharacter_spec (hζ : IsPrimitiveRoot ζ (p ^ 2)) (g : Gp) :
    g ζ = ζ ^ ((padicPrimeSquareCyclotomicCharacter hζ g : ZMod (p ^ 2)).val) := by
  let : IsCyclotomicExtension ({p ^ 2} : Set ℕ) Kp (primeSquareField ζ) :=
    primeSquareField_isCyclotomic hζ
  let : IsGalois Kp (primeSquareField ζ) := primeSquareField_isGalois hζ
  let x : primeSquareField ζ := ⟨ζ, IntermediateField.subset_adjoin Kp _ (Set.mem_singleton ζ)⟩
  have hx : x ^ (p ^ 2) = 1 := Subtype.ext hζ.pow_eq_one
  have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (primeSquareField ζ)
    (primeSquare_cyclotomic_irreducible (p := p)) (g.restrictNormal (primeSquareField ζ)) hx
  have hmap := congrArg (algebraMap (primeSquareField ζ) Ωp) h
  rw [AlgEquiv.restrictNormal_commutes, map_pow] at hmap
  exact hmap

/-- The `p`-th power of a primitive `p²`-th root is a primitive `p`-th root. -/
theorem primitiveRoot_of_primeSquare (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    IsPrimitiveRoot (ζ ^ p) p := by
  have hp : p.Prime := Fact.out
  have he : p ^ 2 / p = p := by
    simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one] using
      Nat.pow_div (x := p) (m := 2) (n := 1) (by decide) hp.pos
  simpa only [he] using hζ.pow_of_dvd hp.ne_zero (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))

/-- Reducing the finite cyclotomic action gives the actual action on the `p`-th roots. -/
theorem padicPrimeSquareCyclotomicCharacter_reduce (hζ : IsPrimitiveRoot ζ (p ^ 2)) (g : Gp) :
    reduce (padicPrimeSquareCyclotomicCharacter hζ g) =
      padicModCyclotomicCharacter (primitiveRoot_of_primeSquare hζ) g := by
  let a := padicPrimeSquareCyclotomicCharacter hζ g
  let h := primitiveRoot_of_primeSquare hζ
  apply Units.ext
  apply ZMod.val_injective
  apply h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← padicModCyclotomicCharacter_spec h g]
  change (ζ ^ p) ^ ((reduce a : ZMod p).val) = g (ζ ^ p)
  have hv : (reduce a : ZMod p).val = (a : ZMod (p ^ 2)).val % p := by
    rw [ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.val_natCast]
  calc
    (ζ ^ p) ^ ((reduce a : ZMod p).val) = (ζ ^ p) ^ ((a : ZMod (p ^ 2)).val) := by
      simpa only [hv, ← h.eq_orderOf] using pow_mod_orderOf (ζ ^ p) (a : ZMod (p ^ 2)).val
    _ = g (ζ ^ p) := by
      rw [map_pow, padicPrimeSquareCyclotomicCharacter_spec hζ g, pow_right_comm]

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]

/-- The original wild image on the `p²`-th roots is the full kernel of reduction modulo `p`. -/
theorem padicWild_image_primeSquareCyclotomicCharacter (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    (padicWildSubgroup p Q).map (padicPrimeSquareCyclotomicCharacter hζ).toMonoidHom =
      (reduce).ker := by
  let χ := padicPrimeSquareCyclotomicCharacter hζ
  let W := (padicWildSubgroup p Q).map χ.toMonoidHom
  have hp : p.Prime := Fact.out
  have hsub : W ≤ (reduce).ker := by
    rintro _ ⟨g, hg, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change reduce (padicPrimeSquareCyclotomicCharacter hζ g) = 1
    rw [padicPrimeSquareCyclotomicCharacter_reduce]
    exact MonoidHom.mem_ker.mp (padicWildSubgroup_le_modCyclotomicCharacter_ker Q _ hg)
  have hcard : Nat.card (reduce).ker = p := by
    have hsize := Subgroup.card_ker_mul_card_of_surjective
      (ZMod.unitsMap_surjective (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)))
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
      Nat.card_eq_fintype_card (α := (ZMod (p ^ 2))ˣ),
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hp, Nat.totient_prime_pow_succ hp 1, pow_one] at hsize
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hsize
  have hnontrivial : W ≠ ⊥ := by
    intro hW
    apply not_mem_padicWild_fixedField_of_isPrimitiveRoot_prime_sq Q hζ
    apply (IntermediateField.mem_fixedField_iff (padicWildSubgroup p Q) ζ).mpr
    intro g hg
    have hχg : χ g ∈ W := ⟨g, hg, rfl⟩
    rw [hW, Subgroup.mem_bot] at hχg
    have hne : p ^ 2 ≠ 1 := (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) hp.one_lt).ne'
    rw [padicPrimeSquareCyclotomicCharacter_spec hζ g]
    change ζ ^ ((χ g : ZMod (p ^ 2)).val) = ζ
    rw [hχg, Units.val_one, ZMod.val_one'' hne, pow_one]
  have hdvd : Nat.card W ∣ p := by
    simpa only [hcard] using Subgroup.card_dvd_of_le hsub
  have hsize : Nat.card W = p :=
    ((Nat.dvd_prime hp).mp hdvd).resolve_left (fun h => hnontrivial (Subgroup.card_eq_one.mp h))
  exact Subgroup.eq_of_le_of_card_ge hsub (hcard.trans hsize.symm).le

/-- The closed subgroup on which the actual action agrees with the prescribed tame character. -/
def cyclotomicSectionSubgroup (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) : Subgroup Gp :=
  (padicPrimeSquareCyclotomicCharacter hζ).toMonoidHom.eqLocus
    (β.comp (padicTameProjection p Q)).toMonoidHom

/-- The graph subgroup consists of elements satisfying the prescribed cyclotomic action. -/
theorem mem_cyclotomicSectionSubgroup (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) (g : Gp) :
    g ∈ cyclotomicSectionSubgroup Q hζ β ↔
      padicPrimeSquareCyclotomicCharacter hζ g = β (padicTameProjection p Q g) := by
  unfold cyclotomicSectionSubgroup
  rfl

/-- The graph condition is closed in the actual absolute Galois group. -/
theorem cyclotomicSectionSubgroup_isClosed (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) :
    IsClosed (cyclotomicSectionSubgroup Q hζ β : Set Gp) :=
  isClosed_eq (padicPrimeSquareCyclotomicCharacter hζ).continuous_toFun
    (β.comp (padicTameProjection p Q)).continuous_toFun

/-- The original tame projection restricted to the prescribed graph subgroup. -/
def cyclotomicSectionProjection (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) :
    cyclotomicSectionSubgroup Q hζ β →ₜ* PadicTameQuotient p Q :=
  ⟨(padicTameProjection p Q).toMonoidHom.comp (cyclotomicSectionSubgroup Q hζ β).subtype,
    (padicTameProjection p Q).continuous_toFun.comp continuous_subtypeVal⟩

/-- The restricted projection evaluates by applying the original projection. -/
theorem cyclotomicSectionProjection_apply (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) (g : cyclotomicSectionSubgroup Q hζ β) :
    cyclotomicSectionProjection Q hζ β g = padicTameProjection p Q g.val := by
  unfold cyclotomicSectionProjection
  rfl

/-- Prescribing the `p²` action keeps the graph subgroup surjective onto the tame quotient. -/
theorem cyclotomicSectionProjection_surjective (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ)
    (hβ : ∀ t, reduce (β t) =
      padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ) t) :
    Function.Surjective (cyclotomicSectionProjection Q hζ β) := by
  intro t
  let π := padicTameProjection p Q
  let χ := padicPrimeSquareCyclotomicCharacter hζ
  obtain ⟨g, hg⟩ := padicTameProjection_surjective p Q t
  let a := β t * (χ g)⁻¹
  have ha : a ∈ (reduce).ker := by
    apply MonoidHom.mem_ker.mpr
    change reduce (β t * (χ g)⁻¹) = 1
    rw [map_mul, map_inv, hβ, padicPrimeSquareCyclotomicCharacter_reduce, ← hg,
      padicTameModCyclotomicCharacter_projection, mul_inv_cancel]
  have hw : a ∈ (padicWildSubgroup p Q).map χ.toMonoidHom :=
    (padicWild_image_primeSquareCyclotomicCharacter Q hζ).symm ▸ ha
  obtain ⟨w, hw, hwχ⟩ := hw
  have hwπ : π w = 1 := (QuotientGroup.eq_one_iff w).2 hw
  have hπ : π (w * g) = t := by rw [map_mul, hwπ, one_mul]; exact hg
  refine ⟨⟨w * g, ?_⟩, hπ⟩
  change χ (w * g) = β (π (w * g))
  change χ w = a at hwχ
  rw [map_mul, hwχ, hπ]
  exact inv_mul_cancel_right _ _

/-- The kernel of the prescribed graph projection is a closed subgroup of wild inertia. -/
theorem cyclotomicSectionProjection_kernel_hasPGroupOpenNormalBasis
    (hζ : IsPrimitiveRoot ζ (p ^ 2)) (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ) :
    ProCGroups.ProC.HasPGroupOpenNormalBasis p
      (cyclotomicSectionProjection Q hζ β).toMonoidHom.ker := by
  let P := padicWildSubgroup p Q
  let E := cyclotomicSectionSubgroup Q hζ β
  let f := cyclotomicSectionProjection Q hζ β
  let H : Subgroup P := E.comap P.subtype
  have hH : IsClosed (H : Set P) :=
    (cyclotomicSectionSubgroup_isClosed Q hζ β).preimage continuous_subtypeVal
  have hpro := ProCGroups.ProC.HasOpenNormalBasisInClass.of_isClosed_subgroup
    (ProCGroups.FiniteGroupClass.pGroup_formation p).isomClosed
    (ProCGroups.FiniteGroupClass.pGroup_subgroupClosed p)
    (padicWildSubgroup_hasPGroupOpenNormalBasis p Q) H hH
  let j : H →* f.toMonoidHom.ker :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩,
      (QuotientGroup.eq_one_iff x.val.val).2 x.val.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hj : Continuous j :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  have hbij : Function.Bijective j := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : f.toMonoidHom.ker => z.val.val) h
    · intro x
      have hx : padicTameProjection p Q x.val.val = 1 := x.property
      exact ⟨⟨⟨x.val.val, (QuotientGroup.eq_one_iff x.val.val).1 hx⟩, x.val.property⟩, rfl⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp (padicWildSubgroup_isClosed p Q).isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : T2Space Gp := krullTopology_t2
  exact ProCGroups.ProC.HasOpenNormalBasisInClass.ofContinuousMulEquiv hpro
    (ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 j hj hbij)

end JannsenWingberg.CyclotomicMarking
