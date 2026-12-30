/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.JannsenWingberg.Tame.TameInertia
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Scalar characters on open tame subgroups

The prime-to-`p` inertia contributes no `p`-power scalar characters. The image of an open
subgroup under the Frobenius degree map has finite index in `ℤ̂` and supplies all of them.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ClassFormation ProCGroups ProCGroups.ProC

private theorem character_eq_one_of_mem_inertia (p q s : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (J : OpenSubgroup (Carrier q))
    (χ : J →ₜ* Multiplicative (ZMod (p ^ s))) (x : J)
    (hx : x.val ∈ inertiaSubgroup q) : χ x = 1 := by
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let K : Set (Carrier q) := Subtype.val '' (χ ⁻¹' {1})
  have hK : IsOpen K :=
    (J.isOpen.isOpenEmbedding_subtypeVal.isOpenMap) _
      ((isOpen_discrete _).preimage χ.continuous_toFun)
  have hKone : 1 ∈ K := ⟨1, Set.mem_singleton_iff.mpr (map_one χ), rfl⟩
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hK hKone
  let π := OpenNormalSubgroup.quotientProj U
  let C := Subgroup.zpowers (π (tau q))
  have hC : inertiaSubgroup q ≤ C.comap π.toMonoidHom := by
    unfold inertiaSubgroup
    apply Subgroup.topologicalClosure_minimal
    · exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers (π (tau q)))
    · exact (isClosed_discrete (C : Set _)).preimage π.continuous_toFun
  let n := orderOf (π (tau q))
  have hpow : π (x.val ^ n) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (hC hx))
  have hxχ : χ (x ^ n) = 1 := by
    obtain ⟨y, hy, hxy⟩ := hU (OpenNormalSubgroup.quotientProj_eq_one_iff.mp hpow)
    exact (Subtype.ext hxy : y = x ^ n) ▸ hy
  have hdiv : orderOf (χ x) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr ((map_pow χ x n).symm.trans hxχ)
  have hdivp : orderOf (χ x) ∣ p ^ s := by
    calc
      orderOf (χ x) ∣ Nat.card (Multiplicative (ZMod (p ^ s))) := orderOf_dvd_natCard (χ x)
      _ = p ^ s := Nat.card_zmod (p ^ s)
  have hCoprime : Nat.Coprime n p :=
    (orderOf_map_coprime_of_tame_relation π.toMonoidHom (relation q)).of_dvd_right hpq
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right s hCoprime) hdiv hdivp)

private def profiniteIntegerEquivSubgroup (D : Subgroup ZHatMul) (hD : D.FiniteIndex) :
    ZHatMul ≃ₜ* D := by
  let A := D.toAddSubgroup'
  have hIndex : A.index ≠ 0 := hD.index_ne_zero
  have hRange := zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero A hIndex
  have hMem : (zHatMulNat A.index).toAddMonoidHom.range ≤ A := hRange.ge
  let k : ZHatMul →* D :=
    { toFun := fun x => ⟨Multiplicative.ofAdd (zHatMulNat A.index x.toAdd),
        hMem ⟨x.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (map_zero (zHatMulNat A.index))
      map_mul' x y := Subtype.ext (map_add (zHatMulNat A.index) x.toAdd y.toAdd) }
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 k
  · exact Continuous.subtype_mk (map_continuous (zHatMulNat A.index)) _
  · refine ⟨?_, ?_⟩
    · intro x y h
      exact zHatMulNat_injective (Nat.pos_of_ne_zero hIndex) (congrArg Subtype.val h)
    · intro y
      have hy : y.val.toAdd ∈ (zHatMulNat A.index).toAddMonoidHom.range := hRange ▸ y.property
      obtain ⟨x, hx⟩ := hy
      exact ⟨Multiplicative.ofAdd x, Subtype.ext hx⟩

private def profiniteIntegerCharacterEquiv (Q : ℕ) [NeZero Q] :
    (ZHatMul →ₜ* Multiplicative (ZMod Q)) ≃ Multiplicative (ZMod Q) := by
  apply Equiv.ofBijective (fun χ => χ (Multiplicative.ofAdd (1 : ZHat)))
  refine ⟨fun _ _ h => zHatMul_continuousHom_ext h, ?_⟩
  intro c
  exact ⟨profinitePowerHom c, profinitePower_one c⟩

/-- If `p` divides the tame exponent `q`, an open tame subgroup has exactly `p ^ s`
characters with coefficients in `ZMod (p ^ s)`, all supplied by its Frobenius degree. -/
theorem card_openSubgroup_integral_characters (p q s : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (J : OpenSubgroup (Carrier q)) :
    Nat.card (J →ₜ* Multiplicative (ZMod (p ^ s))) = p ^ s := by
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let : CompactSpace ↥J.toSubgroup := J.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let d := (degree q).comp (ProCGroups.ContinuousMonoidHom.subtype (J : Subgroup _))
  let D := d.toMonoidHom.range
  let r := ProCGroups.ContinuousMonoidHom.rangeRestrict d
  have hD : D.FiniteIndex := by
    let : J.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    change ((degree q).toMonoidHom.comp J.toSubgroup.subtype).range.FiniteIndex
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.FiniteIndex.map_of_surjective J.toSubgroup (degree_surjective q)
  let e := profiniteIntegerEquivSubgroup D hD
  let d₀ := e.symm.toContinuousMonoidHom.comp r
  have hd₀ : Function.Surjective d₀ :=
    e.symm.surjective.comp d.toMonoidHom.rangeRestrict_surjective
  let pullback (χ : ZHatMul →ₜ* Multiplicative (ZMod (p ^ s))) := χ.comp d₀
  have hbij : Function.Bijective pullback := by
    constructor
    · intro χ ψ h
      apply _root_.ContinuousMonoidHom.ext
      intro x
      obtain ⟨y, rfl⟩ := hd₀ x
      exact DFunLike.congr_fun h y
    · intro χ
      have hK : d.toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
        intro x hx
        apply MonoidHom.mem_ker.mpr
        apply character_eq_one_of_mem_inertia p q s hpq J χ x
        rw [← degree_kernel_eq_inertiaSubgroup]
        exact hx
      let χ₀ := QuotientGroup.liftₜ d.toMonoidHom.ker χ hK
      let a := ProCGroups.ContinuousMonoidHom.quotientKerContinuousMulEquivRange d
      refine ⟨χ₀.comp (a.symm.toContinuousMonoidHom.comp e.toContinuousMonoidHom), ?_⟩
      apply _root_.ContinuousMonoidHom.ext
      intro x
      change χ₀ (a.symm (e (e.symm (r x)))) = χ x
      rw [e.apply_symm_apply]
      change χ₀ (a.symm (d.toMonoidHom.rangeRestrict x)) = χ x
      rw [← ProCGroups.ContinuousMonoidHom.quotientKerContinuousMulEquivRange_mk d x]
      change χ₀ (a.symm (a (QuotientGroup.mk' d.toMonoidHom.ker x))) = χ x
      rw [a.symm_apply_apply]
      rfl
  exact (Nat.card_congr (Equiv.ofBijective pullback hbij)).symm.trans
    ((Nat.card_congr (profiniteIntegerCharacterEquiv (p ^ s))).trans (Nat.card_zmod (p ^ s)))

/-- If `p` divides the tame exponent `q`, an open tame subgroup has exactly `p`
mod-`p` characters. -/
theorem card_openSubgroup_characters (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (J : OpenSubgroup (Carrier q)) :
    Nat.card (J →ₜ* Multiplicative (ZMod p)) = p := by
  have hCoeff (Q : ℕ) (hQ : Q = p ^ 1) :
      Nat.card (J →ₜ* Multiplicative (ZMod Q)) = Q := by
    subst Q
    exact card_openSubgroup_integral_characters p q 1 hpq J
  exact hCoeff p (pow_one p).symm

end JannsenWingberg.TamePresentation
