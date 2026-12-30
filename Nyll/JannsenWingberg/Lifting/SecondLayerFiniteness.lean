/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Nyll.ProCGroups.ProP.FrattiniQuotient
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.JannsenWingberg.Lifting.LowerQCentral

/-! # Finite power–commutator subgroups of class-two quotients -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP
open scoped commutatorElement IsMulCommutative

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section

variable {V : Type*} [T2Space G]
  [Group V] [Finite V] [IsMulCommutative V]

/-- In a central extension of a finite group of exponent dividing `n` by coefficients of
exponent dividing `n`, the closed power–commutator subgroup is finite. Powers and
commutators of representatives of the base suffice to generate it. -/
theorem closedPowerCommutator_finite_of_central_quotient (n : ℕ) (hn : 0 < n)
    (q : G →* V) (hq : Function.Surjective q) (hCentral : q.ker ≤ Subgroup.center G)
    (hKernel : ∀ x ∈ q.ker, x ^ n = 1) (hTarget : ∀ v : V, v ^ n = 1) :
    Finite (closedPowerCommutator n G) := by
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let a (x : G) := s (q x)
  let k (x : G) := x * (a x)⁻¹
  have ha (x : G) : q (a x) = q x := hs (q x)
  have hk (x : G) : k x ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    change q (x * (a x)⁻¹) = 1
    rw [map_mul, map_inv, ha, mul_inv_cancel]
  have hx (x : G) : k x * a x = x := by
    dsimp only [k]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hComm (x y : G) : Commute (k x) y :=
    (Subgroup.mem_center_iff.mp (hCentral (hk x)) y).symm
  have hPower (x : G) : x ^ n = a x ^ n := calc
    _ = (k x * a x) ^ n := congrArg (· ^ n) (hx x).symm
    _ = k x ^ n * a x ^ n := (hComm x (a x)).mul_pow n
    _ = _ := by rw [hKernel (k x) (hk x), one_mul]
  have hBracket (x y : G) : ⁅x, y⁆ = ⁅a x, a y⁆ := calc
    _ = ⁅k x * a x, y⁆ := congrArg (fun z => ⁅z, y⁆) (hx x).symm
    _ = ⁅a x, y⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, (hComm x ⁅a x, y⁆).eq, mul_assoc]
      simp only [mul_assoc, mul_inv_cancel,
        commutatorElement_eq_one_iff_mul_comm.mpr (hComm x y).eq, mul_one]
    _ = ⁅a x, k y * a y⁆ := congrArg (fun z => ⁅a x, z⁆) (hx y).symm
    _ = _ := by
      rw [commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_mul_comm.mpr (hComm y (a x)).eq.symm, one_mul,
        (hComm y ⁅a x, a y⁆).eq, mul_assoc, mul_inv_cancel, mul_one]
  let S := Set.range (fun v : V => s v ^ n) ∪ Set.range (fun t : V × V => ⁅s t.1, s t.2⁆)
  let C := Subgroup.closure S
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hC : C ≤ q.ker := by
    apply (Subgroup.closure_le q.ker).mpr
    rintro _ (⟨v, rfl⟩ | ⟨⟨v, w⟩, rfl⟩)
    · exact MonoidHom.mem_ker.mpr (by rw [map_pow, hs v, hTarget])
    · apply MonoidHom.mem_ker.mpr
      rw [map_commutatorElement, hs v, hs w]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  let : IsMulCommutative C := ⟨⟨fun x y => Subtype.ext <|
    (Subgroup.mem_center_iff.mp (hCentral (hC x.property)) y.val).symm⟩⟩
  let : Finite S := hS.to_subtype
  let : Group.FG C := inferInstanceAs (Group.FG (Subgroup.closure S))
  let : Finite C := CommGroup.finite_of_fg_isMulTorsion C (fun x =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (hKernel x.val (hC x.property))⟩)
  have hClosed : IsClosed (C : Set G) := (Set.toFinite _).isClosed
  have hLe : closedPowerCommutator n G ≤ C := by
    unfold closedPowerCommutator
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hClosed
    · rw [powerSubgroup, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      change x ^ n ∈ C
      rw [hPower]
      exact Subgroup.subset_closure (Or.inl ⟨q x, rfl⟩)
    · apply Subgroup.commutator_le.mpr
      intro x _ y _
      rw [hBracket]
      exact Subgroup.subset_closure (Or.inr ⟨(q x, q y), rfl⟩)
  exact Finite.of_injective (Subgroup.inclusion hLe) (Subgroup.inclusion_injective hLe)

end

/-- The first closed term of the lower power–central series is the power–commutator core. -/
theorem lowerQCentral_first_closure (n : ℕ) :
    (LowerQCentral.term (G := G) n 1).topologicalClosure = closedPowerCommutator n G := by
  rw [LowerQCentral.term_succ, LowerQCentral.term_zero, LowerQCentral.relativePower_eq_closure,
    Subgroup.coe_top, Set.image_univ]
  rfl

/-- A finite first power–central quotient has a finite second power–central quotient. -/
theorem lowerQCentral_second_quotient_finite (n : ℕ) (hn : 0 < n)
    [Finite (powerCommutatorQuotient n G)] :
    Finite (G ⧸ (LowerQCentral.term (G := G) n 2).topologicalClosure) := by
  let A := closedPowerCommutator n G
  let B := (LowerQCentral.term (G := G) n 2).topologicalClosure
  let : B.Normal := Subgroup.is_normal_topologicalClosure _
  let E := G ⧸ B
  let : IsClosed (B : Set G) := Subgroup.isClosed_topologicalClosure _
  let : T2Space E := inferInstanceAs (T2Space (G ⧸ B))
  let j : G →ₜ* E := ⟨QuotientGroup.mk' B, QuotientGroup.continuous_mk⟩
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective B
  have hB : B ≤ A := (Subgroup.topologicalClosure_mono (LowerQCentral.term_succ_le n 1)).trans
    (lowerQCentral_first_closure (G := G) n).le
  let : A.Normal := closedPowerCommutator_normal n G
  let f : E →* powerCommutatorQuotient n G :=
    QuotientGroup.map B A (MonoidHom.id G) hB
  have hf (x : G) : f (j x) = powerCommutatorQuotientMk n G x := rfl
  have hSurj : Function.Surjective f := by
    intro v
    obtain ⟨x, rfl⟩ := powerCommutatorQuotientMk_surjective n G v
    exact ⟨j x, hf x⟩
  have hKer : f.ker ≤ A.map j.toMonoidHom := by
    intro e he
    obtain ⟨x, rfl⟩ := hj e
    refine ⟨x, ?_, rfl⟩
    change x ∈ closedPowerCommutator n G
    rw [← ker_powerCommutatorQuotientMk]
    exact MonoidHom.mem_ker.mpr ((hf x).symm.trans (MonoidHom.mem_ker.mp he))
  have hMapCentral : (LowerQCentral.term (G := G) n 1).map j.toMonoidHom ≤
      Subgroup.center E := by
    rintro _ ⟨x, hx, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨y, rfl⟩ := hj z
    apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
    change ⁅j.toMonoidHom x, j.toMonoidHom y⁆ = 1
    rw [← map_commutatorElement j.toMonoidHom]
    exact (QuotientGroup.eq_one_iff (N := B) _).mpr
      (Subgroup.le_topologicalClosure _ (LowerQCentral.commutator_mem_term_succ n 1 hx y))
  have hClosedCenter : IsClosed (Subgroup.center E : Set E) := by
    change IsClosed {x : E | x ∈ Subgroup.center E}
    simp only [Subgroup.mem_center_iff, Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hCentral : f.ker ≤ Subgroup.center E := hKer.trans (by
    change (closedPowerCommutator n G).map j.toMonoidHom ≤ Subgroup.center E
    rw [← lowerQCentral_first_closure (G := G) n]
    exact Subgroup.map_topologicalClosure_le_of_map_le j.continuous hMapCentral hClosedCenter)
  have hPowers : (A : Set G) ⊆ {x | j x ^ n = 1} := by
    change (closedPowerCommutator n G : Set G) ⊆ _
    rw [← lowerQCentral_first_closure (G := G) n]
    apply closure_minimal _ (isClosed_eq (j.continuous.pow n) continuous_const)
    intro x hx
    change j x ^ n = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := B) _).mpr
      (Subgroup.le_topologicalClosure _ (LowerQCentral.pow_mem_term_succ n 1 hx))
  have hExp (e : E) (he : e ∈ f.ker) : e ^ n = 1 := by
    obtain ⟨x, hx, rfl⟩ := hKer he
    exact hPowers hx
  let : IsMulCommutative (powerCommutatorQuotient n G) :=
    powerCommutatorQuotient_isMulCommutative n G
  let : Finite (closedPowerCommutator n E) :=
    closedPowerCommutator_finite_of_central_quotient n hn f hSurj hCentral hExp
      (powerCommutatorQuotient_pow_eq_one n G)
  have hLe := hKer.trans (closedPowerCommutator_map_le n G j)
  exact (f.finite_iff_finite_ker_range).mpr
    ⟨Finite.of_injective (Subgroup.inclusion hLe) (Subgroup.inclusion_injective hLe), inferInstance⟩

/-- The second closed term of an open normal subgroup gives an open normal ambient kernel
when the first power–central quotient is finite. -/
theorem exists_openNormal_lowerQCentral_second (n : ℕ) (hn : 0 < n)
    (D : OpenNormalSubgroup G) [Finite (powerCommutatorQuotient n D.toSubgroup)] :
    ∃ E : OpenNormalSubgroup G, (E : Subgroup G) =
      (LowerQCentral.term (G := D.toSubgroup) n 2).topologicalClosure.map
        D.toSubgroup.subtype := by
  let N := D.toSubgroup
  let K := (LowerQCentral.term (G := N) n 2).topologicalClosure
  let L := K.map N.subtype
  let : K.Normal := Subgroup.is_normal_topologicalClosure _
  let : Finite (N ⧸ K) := lowerQCentral_second_quotient_finite n hn
  let : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hOpen : IsOpen (L : Set G) := by
    change IsOpen ((Subtype.val : N → G) '' (K : Set N))
    exact D.toOpenSubgroup.isOpen.isOpenMap_subtypeVal _
      (K.isOpen_of_isClosed_of_finiteIndex (Subgroup.isClosed_topologicalClosure _))
  have hChar : K.TopologicallyCharacteristic :=
    Subgroup.TopologicallyCharacteristic.topologicalClosure inferInstance
  have hNormal : L.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    let e := ProCGroups.Subgroup.conjNormalContinuousMulEquiv N g
    refine ⟨e x, ?_, rfl⟩
    change x ∈ K.comap e.toMulEquiv.toMonoidHom
    rw [hChar.comap_eq e]
    exact hx
  exact ⟨{ toOpenSubgroup := ⟨L, hOpen⟩, isNormal' := hNormal }, rfl⟩

end JannsenWingberg
