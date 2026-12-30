/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.FunctionFields.IsSeparableAlgHomApplyEqPow

/-! # Linear independence of Cartier-fixed forms

Choose a basis from a spanning family of fixed forms. Applying Cartier to a
coordinate expansion and using uniqueness fixes every coordinate under
Frobenius. The same expansion therefore works over the prime field.
-/

@[expose] public section

namespace AlgebraicCurve.CartierB

theorem linearIndependent_of_cartier_fixed_zmod {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    [Module (ZMod p) Ω[F⁄K]] (C : Ω[F⁄K] →+ Ω[F⁄K])
    (semi : ∀ (f : F) (η : Ω[F⁄K]), C (f ^ p • η) = f • C η)
    {ι : Type*} [Finite ι] {w : ι → Ω[F⁄K]} (fixed : ∀ i, C (w i) = w i)
    (ind : LinearIndependent (ZMod p) w) : LinearIndependent K w := by
  classical
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : ExpChar K p := .prime Fact.out
  have : PerfectRing K p := inferInstance
  rw [linearIndependent_iff_notMem_span] at ind ⊢
  intro i mem
  let S := w '' (Set.univ \ {i})
  obtain ⟨B, sub, spans, independent⟩ := exists_linearIndependent K S
  have finite : B.Finite :=
    ((Set.toFinite (Set.univ \ {i} : Set ι)).image w).subset sub
  let : Fintype B := finite.fintype
  have span : w i ∈ Submodule.span K (Set.range ((↑) : B → Ω[F⁄K])) := by
    rw [Subtype.range_coe, spans]
    exact mem
  obtain ⟨a, expand⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp span
  let b (j : B) := (frobeniusEquiv K p).symm (a j)
  have pow (j : B) : b j ^ p = a j := (frobeniusEquiv K p).apply_symm_apply (a j)
  have act (j : B) : C (a j • j.val) = b j • j.val := by
    have hj : C j.val = j.val := by
      obtain ⟨m, _, eq⟩ := sub j.property
      rw [← eq, fixed]
    rw [← pow j, ← algebraMap_smul F (b j ^ p), map_pow, semi, hj, algebraMap_smul]
  have other : ∑ j : B, b j • j.val = w i := by
    rw [← fixed i, ← expand, map_sum]
    exact Finset.sum_congr rfl (fun j _ => (act j).symm)
  have eq (j : B) : a j = b j := by
    apply sub_eq_zero.mp
    refine Fintype.linearIndependent_iff.mp independent (fun k => a k - b k) ?_ j
    simp only [sub_smul, Finset.sum_sub_distrib, expand, other, sub_self]
  apply ind i
  rw [← expand]
  refine Submodule.sum_mem _ fun j _ => ?_
  have root : a j ^ Fintype.card (ZMod p) = a j := by
    rw [ZMod.card, eq j, pow, eq j]
  obtain ⟨z, hz⟩ := Polynomial.exists_scalar_of_fixed_power (K := ZMod p)
    Fintype.one_lt_card (FiniteField.isSplittingField_sub (ZMod p) (ZMod p)).splits (a j) root
  have nat : (z.val : K) = a j := by
    rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_zmod_val, hz]
  rw [← nat, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (sub j.property))

theorem linearIndependent_of_cartier_fixed {K F : Type*} [Field K]
    [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hsemi : ∀ (f : F) (η : Ω[F⁄K]), C (f ^ p • η) = f • C η)
    {n : ℕ} {w : Fin n → Ω[F⁄K]} (hfix : ∀ i, C (w i) = w i)
    (hFp : ∀ c : Fin n → ℕ, ∑ i, c i • w i = 0 → ∀ i, p ∣ c i) :
    LinearIndependent K w := by
  let : Module (ZMod p) Ω[F⁄K] := Module.compHom _ (ZMod.castHom (dvd_refl p) K)
  refine linearIndependent_of_cartier_fixed_zmod p C hsemi hfix ?_
  rw [Fintype.linearIndependent_iff]
  intro c relation i
  have hc : ∑ j, (c j).val • w j = 0 := by
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using relation
  exact (ZMod.natCast_zmod_val (c i)).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr (hFp _ hc i))

end AlgebraicCurve.CartierB
