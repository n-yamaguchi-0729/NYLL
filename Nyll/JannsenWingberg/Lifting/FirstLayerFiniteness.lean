/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimeExponentCharacters
public import Nyll.ProCGroups.ProP.H1PowerCommutator
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Finiteness of the first layer from continuous characters -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP
open scoped IsMulCommutative

/-- Finite continuous mod-`p` character space makes the actual closed power–commutator
quotient of a profinite group finite. -/
theorem powerCommutatorQuotient_finite_of_finite_continuousH1
    (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Finite (ContinuousH1ZMod (p := p) (G := G))] : Finite (powerCommutatorQuotient p G) := by
  let Q := powerCommutatorQuotient p G
  let : (closedPowerCommutator p G).Normal := closedPowerCommutator_normal p G
  let hClosed := isClosed_closedPowerCommutator p G
  let : IsClosed (closedPowerCommutator p G : Set G) := hClosed
  let : TotallyDisconnectedSpace Q :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (closedPowerCommutator p G) hClosed
  let : IsMulCommutative Q := powerCommutatorQuotient_isMulCommutative p G
  let χEquiv := (h1CharacterEquiv (p := p) (G := G)).trans
    (characterPowerCommutatorQuotientEquiv (p := p) (G := G))
  let Χ := Q →ₜ* Multiplicative (ZMod p)
  let : Finite Χ := Finite.of_injective χEquiv.symm χEquiv.symm.injective
  let evaluation : Q →* (Χ → Multiplicative (ZMod p)) :=
    { toFun := fun x χ => χ x
      map_one' := funext fun χ => map_one χ
      map_mul' := fun x y => funext fun χ => map_mul χ x y }
  apply Finite.of_injective evaluation
  apply (injective_iff_map_eq_one evaluation).mpr
  intro x hx
  by_contra hne
  obtain ⟨χ, hχ⟩ := ProCGroups.Abelian.exists_prime_character_profinite
    (powerCommutatorQuotient_pow_eq_one p G) hne
  exact hχ (congrFun hx χ)

/-- A finite power–commutator quotient of an open normal subgroup makes its
original closed power–commutator subgroup open and normal in the ambient group.
The exponent is arbitrary; no prime coefficient structure is required. -/
theorem exists_openNormal_closedPowerCommutator_of_finite_quotient
    (p : ℕ) {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : OpenNormalSubgroup G)
    [Finite (powerCommutatorQuotient p D.toSubgroup)] :
    ∃ E : OpenNormalSubgroup G,
      (E : Subgroup G) = (closedPowerCommutator p D.toSubgroup).map D.toSubgroup.subtype := by
  let N := D.toSubgroup
  let K := closedPowerCommutator p N
  let L := K.map N.subtype
  let : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hOpen : IsOpen (L : Set G) := by
    change IsOpen ((Subtype.val : N → G) '' (K : Set N))
    exact D.toOpenSubgroup.isOpen.isOpenMap_subtypeVal _
      (K.isOpen_of_isClosed_of_finiteIndex (isClosed_closedPowerCommutator p N))
  have hNormal : L.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    let e := ProCGroups.Subgroup.conjNormalContinuousMulEquiv N g
    refine ⟨e x, ?_, rfl⟩
    change x ∈ K.comap e.toMulEquiv.toMonoidHom
    rw [(closedPowerCommutator_topologicallyCharacteristic p N).comap_eq e]
    exact hx
  exact ⟨{ toOpenSubgroup := ⟨L, hOpen⟩, isNormal' := hNormal }, rfl⟩

/-- The closed power–commutator subgroup of an open normal subgroup with finite continuous
mod-`p` character space is open and normal in the ambient profinite group. -/
theorem exists_openNormal_closedPowerCommutator_of_finite_continuousH1
    (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (D : OpenNormalSubgroup G)
    [Finite (ContinuousH1ZMod (p := p) (G := D.toSubgroup))] :
    ∃ E : OpenNormalSubgroup G,
      (E : Subgroup G) = (closedPowerCommutator p D.toSubgroup).map D.toSubgroup.subtype := by
  let : CompactSpace D.toSubgroup :=
    isCompact_iff_compactSpace.mp D.toOpenSubgroup.isClosed.isCompact
  let : Finite (powerCommutatorQuotient p D.toSubgroup) :=
    powerCommutatorQuotient_finite_of_finite_continuousH1 p D.toSubgroup
  exact exists_openNormal_closedPowerCommutator_of_finite_quotient p D

end JannsenWingberg
