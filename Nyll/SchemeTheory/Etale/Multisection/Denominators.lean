/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Ring.GeomSum

/-!
# Denominators near a finite closed subscheme

Zariski's main theorem gives integral denominators locally. They form an
ideal of the integral closure. If the closed fibre cut out by `x` is finite,
one denominator can be chosen equal to one modulo `x`.
-/

@[expose] public section

namespace Algebra.EtaleMultisection

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private def denominators (S : Subalgebra A B) (z : B) : Ideal S where
  carrier := {s | (s : B) * z ∈ S}
  zero_mem' := by
    change (0 : B) * z ∈ S
    rw [zero_mul]
    exact S.zero_mem
  add_mem' {s t} hs ht := by
    change ((s : B) + t) * z ∈ S
    rw [add_mul]
    exact S.add_mem hs ht
  smul_mem' s t ht := by
    change (s : B) * t * z ∈ S
    rw [mul_assoc]
    exact S.mul_mem s.property ht

private def commonDenominators (S : Subalgebra A B) : Ideal S :=
  ⨅ z : B, (denominators S z).radical

private lemma mem_commonDenominators {S : Subalgebra A B} {b : S} :
    b ∈ commonDenominators S ↔ ∀ z : B, ∃ m : ℕ, (b : B) ^ m * z ∈ S := by
  rw [commonDenominators, Ideal.mem_iInf]
  rfl

section

variable [FiniteType A B] [QuasiFinite A B]

private lemma map_commonDenominators :
    Ideal.map (integralClosure A B).val.toRingHom
      (commonDenominators (integralClosure A B)) = ⊤ := by
  by_contra h
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ h
  have : QuasiFiniteAt A q := QuasiFinite.instLocalization q.primeCompl
  obtain ⟨b, hbq, hb, h⟩ := zariskisMainProperty_iff.mp
    (ZariskisMainProperty.of_finiteType (R := A) q)
  let b' : integralClosure A B := ⟨b, hb⟩
  have h' : b' ∈ commonDenominators (integralClosure A B) := mem_commonDenominators.mpr h
  exact hbq (hle (Ideal.mem_map_of_mem _ h'))

variable {D : Type*} [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]

/-- A common denominator for the quasi-finite algebra, normalized along `x = 0`. -/
theorem exists_denominator (ε : B →ₐ[A] D) {x : B}
    (hker : RingHom.ker ε.toRingHom = Ideal.span {x}) :
    ∃ b : B, IsIntegral A b ∧ x ∣ 1 - b ∧ ∀ z : B, ∃ m : ℕ, IsIntegral A (b ^ m * z) := by
  let S := integralClosure A B
  let J := commonDenominators S
  let g := ε.toRingHom.comp S.val.toRingHom
  have hg : g.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap A S)
    rw [show g.comp (algebraMap A S) = algebraMap A D from RingHom.ext ε.commutes]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hJ : J ⊔ RingHom.ker g = ⊤ := by
    apply (Ideal.map_eq_top_iff_of_ker_le g le_sup_right hg).mp
    have hmap : Ideal.map g J = ⊤ := by
      rw [← Ideal.map_map, map_commonDenominators, Ideal.map_top]
    rw [Ideal.map_sup, hmap, top_sup_eq]
  obtain ⟨b, hb, z, hz, e⟩ := Submodule.mem_sup.mp (show (1 : S) ∈ J ⊔ RingHom.ker g by
    rw [hJ]; exact Submodule.mem_top)
  refine ⟨b, b.property, ?_, mem_commonDenominators.mp hb⟩
  rw [← Ideal.mem_span_singleton, ← hker]
  have he : 1 - b = z := by rw [← e, add_sub_cancel_left]
  exact show 1 - b ∈ RingHom.ker g from he.symm ▸ hz

end

/-- Replace a denominator by a positive power so that the difference
quotient by `x` becomes integral after multiplying by that same power. -/
theorem exists_power_denominator {x b : B} (hb : IsIntegral A b) (hx : x ∣ 1 - b)
    (h : ∀ z : B, ∃ m : ℕ, IsIntegral A (b ^ m * z)) :
    ∃ (k : ℕ) (c : B), 0 < k ∧ 1 - b ^ k = x * c ∧ IsIntegral A (b ^ k * c) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨m, hm⟩ := h c
  let b' : integralClosure A B := ⟨b, hb⟩
  obtain ⟨s, hs⟩ := one_sub_dvd_one_sub_pow b' (m + 1)
  have hs' : 1 - b ^ (m + 1) = (1 - b) * (s : B) :=
    congrArg (integralClosure A B).val hs
  refine ⟨m + 1, c * s, Nat.succ_pos _, ?_, ?_⟩
  · rw [hs', hc, mul_assoc]
  · rw [pow_succ', mul_assoc b, ← mul_assoc (b ^ m)]
    exact hb.mul (hm.mul s.property)

end Algebra.EtaleMultisection
