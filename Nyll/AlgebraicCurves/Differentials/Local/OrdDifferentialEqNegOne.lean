/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder

/-! # Realizing order bounds at a finite set of places -/

public section

namespace AlgebraicCurve

/-- In degree strictly greater than the canonical degree plus one, all the
pointwise bounds at a nonempty finite set can be attained by a single section. -/
theorem exists_section_exact_on
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
    (hRR : FunctionFieldRiemannRoch K F) {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    (D : Divisor K F) (large : Divisor.degree (canonicalDivisorOf hω) + 1 < Divisor.degree D)
    (S : Finset (Place K F)) (nonempty : S.Nonempty) :
    ∃ f ∈ LSpace D, f ≠ 0 ∧ ∀ v ∈ S, v.ord f = -D v := by
  classical
  have dimension (A : Divisor K F)
      (ha : Divisor.degree (canonicalDivisorOf hω) < Divisor.degree A) :
      (ell A : ℤ) = Divisor.degree A + 1 - genus K F := by
    have neg : Divisor.degree (canonicalDivisorOf hω - A) < 0 := by
      rw [map_sub]
      exact sub_neg.mpr ha
    simpa only [ell_eq_zero_of_degree_neg neg, Nat.cast_zero, sub_zero] using hRR hω A
  let cut (v : ↥S) := D - Finsupp.single (v : Place K F) 1
  let U (v : ↥S) := (LSpace (cut v)).comap (LSpace D).subtype
  have proper (v : ↥S) : U v ≠ ⊤ := by
    intro all
    have eq : LSpace (cut v) = LSpace D := by
      refine le_antisymm (lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))) ?_
      intro x hx
      have hx' : (⟨x, hx⟩ : ↥(LSpace D)) ∈ U v := by rw [all]; exact Submodule.mem_top
      exact hx'
    have hd : Divisor.degree (cut v) = Divisor.degree D - 1 := by
      unfold cut
      rw [map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
        Nat.cast_one, one_mul]
    have same : ell (cut v) = ell D := congrArg (fun W : Submodule K F => Module.finrank K W) eq
    have a := dimension (cut v) (by omega)
    have b := dimension D (by omega)
    omega
  obtain ⟨f, avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  obtain ⟨v, hv⟩ := nonempty
  refine ⟨f, f.property, ?_, fun w hw =>
    ord_eq_neg_of_mem_lSpace_not_mem_sub_single w f.property (avoids ⟨w, hw⟩)⟩
  intro zero
  apply avoids ⟨v, hv⟩
  rw [show f = 0 from Subtype.ext zero]
  exact Submodule.zero_mem _

theorem exists_ordDifferential_eq_neg_one_of_ne {K F : Type*} [Field K]
  [Field F]
    [Algebra K F] [IsAlgClosed K] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : Place K F, w.DCoordGenerates] [Nontrivial (Ω[F⁄K])]
    (hRR : FunctionFieldRiemannRoch K F) {P Q : Place K F} (hPQ : P ≠ Q) :
    ∃ ω : Ω[F⁄K], ω ≠ 0 ∧ P.ordDifferential ω = -1 ∧ Q.ordDifferential ω = -1 ∧
      ∀ v : Place K F, v ≠ P → v ≠ Q → 0 ≤ v.ordDifferential ω := by
  classical
  obtain ⟨η, hη⟩ := exists_ne (0 : Ω[F⁄K])
  let D := canonicalDivisorOf hη + Finsupp.single P 1 + Finsupp.single Q 1
  have large : Divisor.degree (canonicalDivisorOf hη) + 1 < Divisor.degree D := by
    simp only [D, map_add, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, one_mul]
    omega
  obtain ⟨f, hf, nz, sharp⟩ := exists_section_exact_on hRR hη D large {P, Q}
    (Finset.insert_nonempty _ _)
  have order (v : Place K F) : v.ordDifferential (f • η) = v.ord f + v.ordDifferential η :=
    v.ordDifferential_smul nz (v.differentialCoeff_ne_zero hη)
  refine ⟨f • η, smul_ne_zero nz hη, ?_, ?_, fun v hp hq => ?_⟩
  · rw [order, sharp P (Finset.mem_insert_self _ _)]
    unfold D
    rw [add_apply, add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hPQ, canonicalDivisorOf_apply]
    omega
  · rw [order, sharp Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    unfold D
    rw [add_apply, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hPQ.symm,
      canonicalDivisorOf_apply]
    omega
  · have bound := (mem_lSpace_iff_ord.mp hf).resolve_left nz v
    unfold D at bound
    rw [add_apply, add_apply, Finsupp.single_eq_of_ne hp,
      Finsupp.single_eq_of_ne hq, canonicalDivisorOf_apply] at bound
    rw [order]
    omega

end AlgebraicCurve
