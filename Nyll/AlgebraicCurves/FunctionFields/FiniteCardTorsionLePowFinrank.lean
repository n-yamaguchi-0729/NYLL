/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierBLinearIndependent
public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierOperatorUnique
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.IsRegularDiffDlogDvdOrd
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.Logarithmic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import StacksFrontier.RingTheory.Kaehler.PerfectField

/-!
# Bounding the geometric p-torsion

The Cartier fixed part of the regular differentials is a vector space over the prime
field. Its rank is bounded by the genus, since a longer independent family would
remain independent over the constants. The logarithmic derivatives of principal
multiples distinguish torsion classes by the kernel theorem for the universal derivation.
-/

@[expose] public section

open KaehlerDifferential

namespace AlgebraicCurve

universe u v

private theorem card_of_fixed_forms {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    [FiniteDimensional K (regularDiffs K F)] [Module (ZMod p) Ω[F⁄K]]
    (C : Ω[F⁄K] →+ Ω[F⁄K]) (semi : ∀ (f : F) (η : Ω[F⁄K]), C (f ^ p • η) = f • C η)
    (W : Submodule (ZMod p) Ω[F⁄K])
    (regular : ∀ w : W, w.val ∈ regularDiffs K F) (fixed : ∀ w : W, C w.val = w.val) :
    Finite W ∧ Nat.card W ≤ p ^ Module.finrank K (regularDiffs K F) := by
  let d := Module.finrank K (regularDiffs K F)
  have bound : Module.rank (ZMod p) W < ↑(d + 1) := by
    apply lt_of_not_ge
    intro large
    obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_rank (R := ZMod p) (M := W) large
    have ind := hb.map' W.subtype (Submodule.ker_subtype _)
    have overK : LinearIndependent K (fun i => (b i).val) :=
      CartierB.linearIndependent_of_cartier_fixed_zmod p C semi (fun i => fixed (b i)) ind
    have smaller : LinearIndependent K
        (fun i => (⟨(b i).val, regular (b i)⟩ : regularDiffs K F)) :=
      by
        apply LinearIndependent.of_comp (regularDiffs K F).subtype
        exact overK
    exact Nat.not_succ_le_self d
      (by simpa only [Fintype.card_fin] using smaller.fintype_card_le_finrank)
  have : Module.Finite (ZMod p) W :=
    Module.rank_lt_aleph0_iff.mp (bound.trans Cardinal.natCast_lt_aleph0)
  rw [← Module.finrank_eq_rank, Nat.cast_lt] at bound
  have : Finite W := Module.finite_of_finite (ZMod p)
  refine ⟨this, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt_succ bound)

private theorem principal_of_dlog_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    {A B : Divisor K F} {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (a : ∀ v : Place K F, v.ord f = (p : ℤ) * A v)
    (b : ∀ v : Place K F, v.ord g = (p : ℤ) * B v)
    (h : dlog K f = dlog K g) : Divisor.IsPrincipal (A - B) := by
  have nz := div_ne_zero hf hg
  have vanish : dlog K (f / g) = 0 := by
    refine add_right_cancel (show dlog K (f / g) + dlog K g = 0 + dlog K g from ?_)
    rw [← dlog_mul nz hg, div_mul_cancel₀ _ hg, zero_add, h]
  change (f / g)⁻¹ • D K F (f / g) = 0 at vanish
  have zero : D K F (f / g) = 0 :=
    (smul_eq_zero.mp vanish).resolve_left (inv_ne_zero nz)
  obtain ⟨r, root⟩ := (D_eq_zero_iff_exists_pow_eq (k := K) p _).mp zero
  have hp := (Fact.out : p.Prime).ne_zero
  refine ⟨r, fun hr => nz (root.symm.trans (by rw [hr, zero_pow hp])), ?_⟩
  refine Divisor.orders_of_power_root hp ?_ root.symm
  intro v
  rw [div_eq_mul_inv, v.ord_mul hf (inv_ne_zero hg), v.ord_inv, a v, b v,
    sub_apply, mul_sub, sub_eq_add_neg]

theorem finite_and_card_torsion_le_pow_finrank
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    [FiniteDimensional K (AlgebraicCurve.regularDiffs K F)]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    Finite (AlgebraicCurve.Pic0.torsion K F p) ∧
      Nat.card (AlgebraicCurve.Pic0.torsion K F p) ≤
        p ^ Module.finrank K (AlgebraicCurve.regularDiffs K F) := by
  classical
  obtain ⟨C, ⟨semi, -, log⟩, -⟩ := cartierOperator_existsUnique (K := K) p x
  let : Module (ZMod p) Ω[F⁄K] := Module.compHom _ (ZMod.castHom (dvd_refl p) K)
  let W : Submodule (ZMod p) Ω[F⁄K] :=
    { carrier := {ω | ω ∈ regularDiffs K F ∧ C ω = ω}
      zero_mem' := ⟨(regularDiffs K F).zero_mem, map_zero C⟩
      add_mem' := fun {ω η} h k =>
        ⟨add_mem h.1 k.1, by rw [map_add, h.2, k.2]⟩
      smul_mem' := by
        intro a ω h
        rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
        exact ⟨(regularDiffs K F).nsmul_mem h.1 _, by rw [map_nsmul, h.2]⟩ }
  obtain ⟨finite, bound⟩ := card_of_fixed_forms p C semi W (fun w => w.property.1)
    (fun w => w.property.2)
  let q := QuotientAddGroup.mk' (degreeRelations K F)
  choose A f rep nz divisible ord using fun c : Pic0.torsion K F p =>
    Pic0.exists_mk_eq_and_dvd_ord_of_mem_torsion c.property
  have belongs (c : Pic0.torsion K F p) : dlog K (f c) ∈ W := by
    refine ⟨mem_regularDiffs_of_isRegularDiff
      (isRegularDiff_dlog_of_dvd_ord p x (g := f c) (divisible c)), ?_⟩
    have scale : f c ^ p • dlog K (f c) = f c ^ (p - 1) • D K F (f c) := by
      rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero, mul_smul, dlog,
        smul_inv_smul₀ (nz c)]
    calc
      _ = (f c)⁻¹ • (f c • C (dlog K (f c))) := (inv_smul_smul₀ (nz c) _).symm
      _ = dlog K (f c) := by rw [← semi, scale, log, dlog]
  let j : Pic0.torsion K F p → W := fun c => ⟨dlog K (f c), belongs c⟩
  have inj : Function.Injective j := by
    intro c e h
    apply Subtype.ext
    rw [← rep c, ← rep e, ← sub_eq_zero]
    change q (A c) - q (A e) = 0
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff (A c - A e)).mpr
    exact AddSubgroup.mem_addSubgroupOf.mpr
      (principal_of_dlog_eq p (A := (A c : Divisor K F)) (B := (A e : Divisor K F))
        (nz c) (nz e) (ord c) (ord e) (congrArg Subtype.val h))
  exact ⟨Finite.of_injective j inj, (Nat.card_le_card_of_injective j inj).trans bound⟩

end AlgebraicCurve
