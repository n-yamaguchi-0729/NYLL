/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupFixedInertiaSquare
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedFrobenius
public import Nyll.JannsenWingberg.Cohomology.OddCupInertiaFactors
public import Nyll.JannsenWingberg.Cohomology.OddCupProjectorGlue
public import Nyll.JannsenWingberg.Cohomology.OddCupSparseComparison
public import Nyll.JannsenWingberg.Cohomology.OddCupTameUnit

/-! # The projection on the dyadic regular group-ring form -/

public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

private theorem finite_groupAlgebra {R G : Type*} [CommRing R] [Finite R] [Group G] [Finite G] :
    Finite R[G] :=
  Finite.of_injective (fun x : R[G] => (x.coeff : G → R)) (fun x y h => by
    ext g
    exact congrFun h g)

/-- The odd cup coefficient has a hyperbolic projection on the dyadic group
ring. The local projections on the two kinds of fixed inertia factors and
the exchanged factors glue across the canonical inertia splitting. -/
theorem exists_oddCup_primePower_kernelProjector_dyadic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : 2 < p) (hG : IsPGroup 2 G) (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤)
    (f : ℕ) (hf : Odd f) (hConj : s * t * s⁻¹ = t ^ (p ^ f))
    (hSign : η t ^ ((p - 1) / 2) = -1) (a k : ℕ)
    (rV : (ZMod p)ˣ) (hrV : (rV : ZMod p) ^ 2 = -(η (s * t ^ a) : ZMod p)) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ a
    let z := t ^ ((p + 1) / 2)
    let w := s * t ^ (a + (2 * k + 1))
    let n := Nat.card G * (p - 1)
    let P (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ m
    let b := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) b
    ∃ e : A, e * e = e ∧
      e * (twistedGroupAlgebraStar η q - q) +
        (twistedGroupAlgebraStar η q - q) * twistedGroupAlgebraStar η e =
          twistedGroupAlgebraStar η q - q := by
  classical
  intro R A i u v z w n P b q
  let θ (g : G) : A := MonoidAlgebra.single (g ^ 2) (↑(η g)⁻¹ : R)
  let E (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n, θ g ^ m
  let δ (g : G) := i g - twistedGroupAlgebraStar η (i g)
  let d := (↑(η u)⁻¹ : R) • δ u + (↑(η v)⁻¹ : R) • (δ v * E u) +
    ((↑(η w)⁻¹ : R) • δ w + (↑(η z)⁻¹ : R) • δ z) * (E v * E u)
  let : Finite A := finite_groupAlgebra
  have hOdd := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hpCard : ¬ p ∣ Nat.card G := by
    obtain ⟨k, hk⟩ := isPGroup_iff_card_dvd_pow.mp hG
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((Fact.out : p.Prime).dvd_of_dvd_pow (h.trans hk)))
  let : NeZero (Nat.card G : R) := ⟨mt (ZMod.natCast_eq_zero_iff _ p).mp hpCard⟩
  let : IsSemisimpleRing A := inferInstance
  have hpPred : 0 < p - 1 := by omega
  have hn : 0 < n := Nat.mul_pos Nat.card_pos hpPred
  have hpn : ¬ p ∣ n := (Fact.out : p.Prime).not_dvd_mul hpCard
    (fun h => (by omega : ¬ p ≤ p - 1) (Nat.le_of_dvd hpPred h))
  have hPow (g : G) : g ^ n = 1 := by
    change g ^ (Nat.card G * (p - 1)) = 1
    rw [pow_mul, pow_card_eq_one', one_pow]
  have hN : (n : R)⁻¹ * (n : R) = 1 :=
    inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff n p).mp hpn)
  have hDUnit : IsUnit d := isUnit_oddCup_primePower_tameSparseCoefficient η s t hp hGen
    f hf hConj hSign a k
    hn hpn (hPow u) (hPow v) (η u)⁻¹ (η v)⁻¹ (η w)⁻¹ (η z)⁻¹
  obtain ⟨hC₁, hC₁₂, _⟩ := oddCup_nestedProjector_primePower_facts η s t hGen f hf hOdd hConj a
    n hn hpn _ hN (hPow u) (hPow v)
  have hEq : twistedGroupAlgebraStar η q - q = d :=
    twistedAuxiliaryCoefficient_eq_sparse η u v w z n _ (hPow u) (hPow v) hN hC₁ hC₁₂
  have hDSkew : twistedGroupAlgebraStar η d = -d := by
    rw [← hEq, map_sub, twistedGroupAlgebraStar_involutive η q, neg_sub]
  let I := Subgroup.zpowers t
  let : CommGroup I := IsCyclic.commGroup
  let τ : I := ⟨t, Subgroup.mem_zpowers t⟩
  have hI : Subgroup.zpowers τ = ⊤ := by
    rw [← Subgroup.map_subtype_inj, MonoidHom.map_zpowers,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rfl
  obtain ⟨ℓ, ht⟩ := hG t
  have ht₀ : τ ^ (2 ^ ℓ) = 1 := Subtype.ext ht
  have hpOrder : p.Coprime (orderOf τ) := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro h
    have ht' := (Fact.out : p.Prime).dvd_of_dvd_pow (h.trans (orderOf_dvd_of_pow_eq_one ht₀))
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ht')
  let : Finite (R[I]) := finite_groupAlgebra
  let : IsArtinianRing (R[I]) := isArtinian_of_finite
  let : IsReduced (R[I]) := isReduced_cyclicInertiaGroupAlgebra τ hI hpOrder
  let T := MaximalSpectrum (R[I])
  let : Fintype T := Fintype.ofFinite T
  let : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Fintype.equivFin T).injective
  obtain ⟨j, σ, hInv, hJ, hC, hS, hBranch⟩ :=
    exists_tameInertia_primePower_centralFactors
    hOdd I.subtype τ s f hI hGen hConj ht₀ η
  have hFixed (m : T) (hm : σ m = m) :
      ∃ e : A, e * j m = e ∧ e * e = e ∧
        e * d + d * twistedGroupAlgebraStar η e = j m * d := by
    have hSj : twistedGroupAlgebraStar η (j m) = j m := (hS m).trans (congrArg j hm)
    rcases hBranch m hm with h₁ | h₂
    · exact exists_twistedCupProjector_of_primePower_inertia_square hp η s t hGen
        f hf hConj a (a + (2 * k + 1)) hSign hn hpn
        (hPow u) (hPow v) (η u)⁻¹ (η v)⁻¹ (η w)⁻¹ (η z)⁻¹ (j m) (hJ.idem m) (hC m)
        hSj h₁ hDUnit hDSkew
    · exact exists_oddCup_primePower_fixedFrobeniusProjection η s t hp hGen
        f hf hConj a (a + (2 * k + 1)) hSign rV hrV n hn hpn
        (hPow s) (hPow u) (hPow v) (j m) (hJ.idem m) (hC m) hSj h₂ hDUnit
  obtain ⟨e, he, hp⟩ := exists_twistedCupProjector_of_centralInertiaFactors η d j hJ hC
    σ hInv hS hFixed
  rw [hEq]
  exact ⟨e, he, hp⟩

/-- The odd cup coefficient has a hyperbolic projection on the dyadic group
ring. The local projections on the two kinds of fixed inertia factors and
the exchanged factors glue across the canonical inertia splitting. -/
theorem exists_oddCup_kernelProjector_dyadic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : 2 < p) (hG : IsPGroup 2 G) (η : G →* (ZMod p)ˣ) (s t : G)
    (hGen : Subgroup.closure ({s, t} : Set G) = ⊤) (hConj : s * t * s⁻¹ = t ^ p)
    (hSign : η t ^ ((p - 1) / 2) = -1) (hηs : η s = 1) :
    let R := ZMod p
    let A := R[G]
    let i := MonoidAlgebra.of R G
    let u := t ^ (p + 1)
    let v := s * t ^ ((p - 1) / 2)
    let z := t ^ ((p + 1) / 2)
    let w := s * z
    let n := Nat.card G * (p - 1)
    let P (g : G) := (n : R)⁻¹ • ∑ m ∈ Finset.range n,
      MonoidAlgebra.single (g ^ 2) (η g : R) ^ m
    let b := i u + i v * P u + (i w + i z) * P v * P u
    let q := twistedGroupAlgebraStar (1 : G →* Rˣ) b
    ∃ e : A, e * e = e ∧
      e * (twistedGroupAlgebraStar η q - q) +
        (twistedGroupAlgebraStar η q - q) * twistedGroupAlgebraStar η e =
          twistedGroupAlgebraStar η q - q := by
  intro R A i u v z w n P b q
  have hηv : η (s * t ^ ((p - 1) / 2)) = -1 := by
    rw [map_mul, hηs, map_pow, hSign, one_mul]
  have hRoot : ((1 : (ZMod p)ˣ) : ZMod p) ^ 2 = -(η (s * t ^ ((p - 1) / 2)) : ZMod p) := by
    rw [hηv, Units.val_neg, Units.val_one, neg_neg, one_pow]
  have hb : (p - 1) / 2 + (2 * 0 + 1) = (p + 1) / 2 := by omega
  have supplied := exists_oddCup_primePower_kernelProjector_dyadic hp hG η s t hGen 1
    (by decide) (by simpa only [pow_one] using hConj) hSign ((p - 1) / 2) 0 1 hRoot
  simpa only [hb] using supplied

end JannsenWingberg
