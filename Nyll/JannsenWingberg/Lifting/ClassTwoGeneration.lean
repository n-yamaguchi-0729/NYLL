/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ClassTwoCocycleCoordinates

/-! # Basis powers and commutators generate the second layer -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP
open scoped BigOperators commutatorElement IsMulCommutative

variable {p d : ℕ}
local notation "V" => Multiplicative (Fin d → ZMod p)

private theorem closedPowerCommutator_eq_closure_coordinates_of_neZero [NeZero p]
    {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalGroup E]
    (q : E →* V) (hCentral : q.ker ≤ Subgroup.center E)
    (hExp : ∀ x ∈ q.ker, x ^ p = (1 : E))
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i) :
    closedPowerCommutator p E = Subgroup.closure
      (Set.range (fun i => y i ^ p) ∪
        Set.range (fun t : {t : Fin d × Fin d // t.1 < t.2} => ⁅y t.val.1, y t.val.2⁆)) := by
  let S := Subgroup.closure (Set.range (fun i => y i ^ p) ∪
    Set.range (fun t : {t : Fin d × Fin d // t.1 < t.2} => ⁅y t.val.1, y t.val.2⁆))
  have hKP (i : Fin d) : y i ^ p ∈ q.ker :=
    MonoidHom.mem_ker.mpr ((map_pow q (y i) p).trans (finiteCoordinateQuotient_pow _))
  have hKC (j i : Fin d) : ⁅y j, y i⁆ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hSP (i : Fin d) : y i ^ p ∈ S := Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have hSC (i j : Fin d) (hij : i < j) : ⁅y i, y j⁆ ∈ S :=
    Subgroup.subset_closure (Or.inr ⟨⟨(i, j), hij⟩, rfl⟩)
  have hLe : S ≤ q.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
    · exact hKP i
    · exact hKC t.val.1 t.val.2
  let : S.Normal := S.normal_of_le_center (hLe.trans hCentral)
  let t := QuotientGroup.mk' S
  let U := S.comap (Subgroup.center E).subtype
  let s (v : V) := finiteCentralSection y v.toAdd
  let power (i : Fin d) : Subgroup.center E := ⟨y i ^ p, hCentral (hKP i)⟩
  let bracket (j i : Fin d) : Subgroup.center E := ⟨⁅y j, y i⁆, hCentral (hKC j i)⟩
  have hSMul (v w : V) : t (s v) * t (s w) = t (s (v * w)) := by
    let factor :=
      (∏ i, ∏ j, if i < j then bracket j i ^ ((v.toAdd j).val * (w.toAdd i).val) else 1) *
        ∏ i, power i ^ (((v.toAdd i).val + (w.toAdd i).val) / p)
    have hFactor : factor.val ∈ S := by
      change factor ∈ U
      unfold factor
      apply U.mul_mem
      · apply U.prod_mem
        intro i _
        apply U.prod_mem
        intro j _
        by_cases hij : i < j
        · rw [ite_eq_left hij]
          refine U.pow_mem ?_ _
          change ⁅y j, y i⁆ ∈ S
          rw [← commutatorElement_inv]
          exact S.inv_mem (hSC i j hij)
        · rw [ite_eq_right hij]
          exact U.one_mem
      · apply U.prod_mem
        intro i _
        exact U.pow_mem (hSP i) _
    have hMul := finiteCentralSection_mul y power bracket (fun _ => rfl) (fun _ _ => rfl)
      v.toAdd w.toAdd
    change s v * s w = factor.val * s (v * w) at hMul
    have hOne : t factor.val = 1 := (QuotientGroup.eq_one_iff (N := S) _).mpr hFactor
    rw [← map_mul, hMul, map_mul, hOne, one_mul]
  let F := MonoidHom.mk' (fun v => t (s v)) (fun v w => (hSMul v w).symm)
  have hs (v : V) : q (s v) = v := by
    have h := map_finiteCentralSection q y hy v.toAdd
    exact h.trans (ofAdd_toAdd v)
  let k (x : E) := x * (s (q x))⁻¹
  have hk (x : E) : k x ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    change q (x * (s (q x))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]
  have hx (x : E) : x = k x * s (q x) := by
    dsimp only [k]
    rw [inv_mul_cancel_right]
  have hComm (x z : E) : Commute (k x) z :=
    (Subgroup.mem_center_iff.mp (hCentral (hk x)) z).symm
  have hPow (x : E) : x ^ p ∈ S := by
    apply (QuotientGroup.eq_one_iff (N := S) _).mp
    change t (x ^ p) = 1
    rw [hx x, (hComm x (s (q x))).mul_pow, hExp (k x) (hk x), one_mul, map_pow]
    change (F (q x)) ^ p = 1
    rw [← map_pow, finiteCoordinateQuotient_pow, map_one]
  have hBracket (x z : E) : ⁅x, z⁆ ∈ S := by
    apply (QuotientGroup.eq_one_iff (N := S) _).mp
    change t ⁅x, z⁆ = 1
    rw [hx x, commutatorElement_mul_left_eq_conj_mul, (hComm x ⁅s (q x), z⁆).eq,
      mul_inv_cancel_right, commutatorElement_eq_one_iff_mul_comm.mpr (hComm x z).eq, mul_one]
    rw [hx z, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.mpr (hComm z (s (q x))).eq.symm, one_mul,
      (hComm z ⁅s (q x), s (q z)⁆).eq, mul_inv_cancel_right, map_commutatorElement]
    change ⁅F (q x), F (q z)⁆ = 1
    rw [← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _), map_one]
  change closedPowerCommutator p E = S
  apply le_antisymm
  · unfold closedPowerCommutator
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) (isClosed_discrete _)
    · rw [powerSubgroup, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact hPow x
    · exact Subgroup.commutator_le.mpr (fun x _ z _ => hBracket x z)
  · apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i, rfl⟩ | ⟨t₀, rfl⟩)
    · exact pow_mem_closedPowerCommutator p E (y i)
    · apply commutator_le_closedPowerCommutator p E
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- With a central kernel killed by a positive exponent, the power-commutator subgroup
is generated by the powers and increasing-pair commutators of the same basis lifts. -/
theorem closedPowerCommutator_eq_closure_integralClassTwo_coordinates
    (Q : ℕ+)
    {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalGroup E]
    (q : E →* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (hCentral : q.ker ≤ Subgroup.center E)
    (hExp : ∀ x ∈ q.ker, x ^ (Q : ℕ) = (1 : E))
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i) :
    closedPowerCommutator (Q : ℕ) E = Subgroup.closure
      (Set.range (fun i => y i ^ (Q : ℕ)) ∪
        Set.range (fun t : {t : Fin d × Fin d // t.1 < t.2} => ⁅y t.val.1, y t.val.2⁆)) := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  exact closedPowerCommutator_eq_closure_coordinates_of_neZero q hCentral hExp y hy

variable [Fact p.Prime]

/-- If the kernel of a discrete central extension of the coordinate quotient is killed by
`p`, its power-commutator subgroup is generated by the basis powers and increasing-pair
commutators. -/
theorem closedPowerCommutator_eq_closure_classTwo_coordinates
    {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalGroup E]
    (q : E →* V) (hCentral : q.ker ≤ Subgroup.center E)
    (hExp : ∀ x ∈ q.ker, x ^ p = (1 : E))
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i) :
    closedPowerCommutator p E = Subgroup.closure
      (Set.range (fun i => y i ^ p) ∪
        Set.range (fun t : {t : Fin d × Fin d // t.1 < t.2} => ⁅y t.val.1, y t.val.2⁆)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact closedPowerCommutator_eq_closure_coordinates_of_neZero q hCentral hExp y hy

end JannsenWingberg
