/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ProfiniteFrattini
public import Nyll.JannsenWingberg.Lifting.SecondLayerFiniteness

/-! # Kernel of the map between the first two closed power-central quotients -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP
open scoped commutatorElement

/-- A finite marking with the closed power-commutator kernel induces a surjection on
the second closed quotient. Its kernel is its own power-commutator subgroup, is central
and has exponent dividing the same positive modulus `Q`. -/
theorem exists_integralClassTwoQuotient
    (Q : ℕ+) {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group V] [TopologicalSpace V] [Finite V]
    (r : G →ₜ* V) (hSurj : Function.Surjective r)
    (_hKer : r.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) G) :
    let N := (LowerQCentral.term (G := G) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (_ : DiscreteTopology (G ⧸ N)) (q : G ⧸ N →ₜ* V),
      q.comp j = r ∧ Function.Surjective q ∧
        q.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) (G ⧸ N) ∧
        q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N) ∧
        ∀ x ∈ q.toMonoidHom.ker, x ^ (Q : ℕ) = 1 := by
  intro N inst j
  let p : ℕ := Q
  let C := G ⧸ N
  let _ : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  let _ : T2Space C := inferInstanceAs (T2Space (G ⧸ N))
  let e := QuotientGroup.quotientKerEquivOfSurjective r.toMonoidHom hSurj
  let _ : Finite (powerCommutatorQuotient p G) := by
    change Finite (G ⧸ closedPowerCommutator p G)
    rw [← _hKer]
    exact Finite.of_injective e e.injective
  let _ : Finite C := lowerQCentral_second_quotient_finite p Q.pos
  let _ : DiscreteTopology C := Finite.instDiscreteTopology
  have hN : N ≤ r.toMonoidHom.ker := by
    rw [_hKer, ← lowerQCentral_first_closure]
    exact Subgroup.topologicalClosure_mono (LowerQCentral.term_succ_le p 1)
  let q := ProCGroups.QuotientGroup.liftₜ N r hN
  have hqr (x : G) : q (j x) = r x := ProCGroups.QuotientGroup.liftₜ_apply_mk N r hN x
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨x, hx⟩ := hSurj v
    exact ⟨j x, (hqr x).trans hx⟩
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  have hMap : q.toMonoidHom.ker = (closedPowerCommutator p G).map j.toMonoidHom := by
    rw [← _hKer]
    ext z
    obtain ⟨x, rfl⟩ := hj z
    constructor
    · exact fun h => ⟨x, MonoidHom.mem_ker.mpr ((hqr x).symm.trans (MonoidHom.mem_ker.mp h)), rfl⟩
    · rintro ⟨y, hy, h⟩
      exact MonoidHom.mem_ker.mpr ((congrArg q h).symm.trans ((hqr y).trans
        (MonoidHom.mem_ker.mp hy)))
  have hTerm : q.toMonoidHom.ker = (LowerQCentral.term (G := G) p 1).map j.toMonoidHom := by
    rw [hMap, ← lowerQCentral_first_closure]
    exact le_antisymm (Subgroup.map_topologicalClosure_le_of_map_le j.continuous le_rfl
      (isClosed_discrete _)) (Subgroup.map_mono (Subgroup.le_topologicalClosure _))
  refine ⟨inferInstance, q, ContinuousMonoidHom.ext hqr, hq, ?_, ?_, ?_⟩
  · rw [hMap, closedPowerCommutator_map_eq_of_surjective_finite j hj]
  · rw [hTerm]
    rintro _ ⟨x, hx, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨y, rfl⟩ := hj z
    apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
    change ⁅j.toMonoidHom x, j.toMonoidHom y⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff (N := N) _).mpr
      (Subgroup.le_topologicalClosure _ (LowerQCentral.commutator_mem_term_succ p 1 hx y))
  · intro x hx
    rw [hTerm] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := N) _).mpr
      (Subgroup.le_topologicalClosure _ (LowerQCentral.pow_mem_term_succ p 1 ha))

/-- The original prime-coefficient quotient is the same construction at the
positive modulus `p`. -/
theorem exists_classTwoQuotient
    {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group V] [TopologicalSpace V] [Finite V]
    (r : G →ₜ* V) (hSurj : Function.Surjective r)
    (_hKer : r.toMonoidHom.ker = closedPowerCommutator p G) :
    let N := (LowerQCentral.term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ (_ : DiscreteTopology (G ⧸ N)) (q : G ⧸ N →ₜ* V),
      q.comp j = r ∧ Function.Surjective q ∧
        q.toMonoidHom.ker = closedPowerCommutator p (G ⧸ N) ∧
        q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N) ∧
        ∀ x ∈ q.toMonoidHom.ker, x ^ p = 1 :=
  exists_integralClassTwoQuotient ⟨p, (Fact.out : p.Prime).pos⟩ r hSurj _hKer

end JannsenWingberg
