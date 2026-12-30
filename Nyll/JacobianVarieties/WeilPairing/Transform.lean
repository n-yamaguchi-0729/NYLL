/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.Transfer

/-! # Pulling back and taking norms of representatives -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.WeilRepresentative

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    {n : ℕ} (u : F →ₐ[K] L) (hu : u.toRingHom.IsIntegral)
    [HasPrincipalDivisors K L]

/-- Pull a representative up the map of curves. -/
def pull (splitL : ∀ v : Place K L, v.IsRational) (a : WeilRepresentative K F n) :
    WeilRepresentative K L n where
  divisor := Divisor.pullbackAlong u hu a.divisor
  witness := Units.mk0 (u a.witness) ((_root_.map_ne_zero u).mpr a.witness.ne_zero)
  orders := Divisor.ord_algebraMap_eq_mul_pullbackAlong u hu a.orders
  split v _ := splitL v

theorem mem_pull (splitL : ∀ v : Place K L, v.IsRational) (a : WeilRepresentative K F n)
    (w : Place K L) :
    w ∈ (a.pull u hu splitL).divisor.support ↔ w.restrictAlong u hu ∈ a.divisor.support := by
  have h : (Place.ramificationIndexAlong u w : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Place.one_le_ramificationIndexAlong u hu w))
  simp only [Finsupp.mem_support_iff, pull, Divisor.pullbackAlong_apply, ne_eq,
    mul_eq_zero, or_iff_right h]

variable (fin : FiniteAlong K u) (norm : NormFormulaAlong K u fin)
    (splitF : ∀ v : Place K F, v.IsRational)

/-- The norm of the witness represents the pushforward. -/
def push (b : WeilRepresentative K L n) : WeilRepresentative K F n := by
  let : Algebra F L := algebraAlong u
  have : Module.Finite F L := fin
  exact ⟨Divisor.pushforwardAlong u hu b.divisor,
    Units.mk0 (Algebra.norm F (b.witness : L)) (Algebra.norm_ne_zero_iff.mpr b.witness.ne_zero),
    Divisor.ord_norm_eq_mul_pushforwardAlong u hu fin norm b.witness.ne_zero b.orders,
    fun v _ => splitF v⟩

/-- The moving condition upstairs descends along the map, even when pushforward
can cancel terms in a fibre. -/
def descend (splitL : ∀ v : Place K L, v.IsRational)
    (a : WeilRepresentative K F n) (b : WeilRepresentative K L n)
    (h : Disjoint (a.pull u hu splitL).divisor.support b.divisor.support) :
    WeilDatum K F n := by
  classical
  refine ⟨a, b.push u hu fin norm splitF, Finset.disjoint_left.mpr ?_⟩
  intro v ha hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp
    (Divisor.support_pushforwardAlong_subset u hu b.divisor hb)
  exact Finset.disjoint_left.mp h ((a.mem_pull u hu splitL w).mpr ha) hw

end AlgebraicCurve.WeilRepresentative

end
