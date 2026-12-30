module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonneg
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd

/-!
# Order of an exact differential from the logarithmic residue
-/

public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [CharZero K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]

omit [CharZero K] in
private theorem unit_of_nonzero_evaluation (v : Place K F) {z : F}
    (hz : z ∈ v.toValuationSubring) (he : v.evalAt z ≠ 0) :
    z ≠ 0 ∧ v.ord z = 0 := by
  have hz' : ¬ (z = 0 ∨ 0 < v.ord z) := by
    intro h
    apply he
    have e := v.evalAt_congr hz (v.algebraMap_mem' (0 : K))
      (by simpa only [map_zero, sub_zero] using h)
    exact e.trans (v.evalAt_algebraMap 0)
  exact ⟨fun h => hz' (.inl h), le_antisymm
    (le_of_not_gt fun h => hz' (.inr h)) (v.ord_nonneg_of_mem hz)⟩

include x in
theorem ordDiff_D_eq_ord_sub_one (v : Place K F) {f : F} (hf : v.ord f ≠ 0) :
    v.ordDiff (D K F f) = v.ord f - 1 := by
  have nf : f ≠ 0 := by
    intro h
    exact hf (by rw [h, v.ord_zero])
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have ht := v.ord_coe_irreducible hπ
  obtain ⟨hm, he⟩ := mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord x v ht nf
  obtain ⟨nz, ho⟩ := unit_of_nonzero_evaluation v hm
    (by rw [he]; exact_mod_cast hf)
  have nt : (π : F) ≠ 0 := by
    intro h
    exact nz (by rw [h, zero_mul, zero_div])
  have nc : Place.diffCoeff (π : F) (D K F f) ≠ 0 := by
    intro h
    exact nz (by rw [h, mul_zero, zero_div])
  rw [div_eq_mul_inv, v.ord_mul (mul_ne_zero nt nc) (inv_ne_zero nf),
    v.ord_mul nt nc, ht, v.ord_inv] at ho
  rw [ordDiff_eq_ord_diffCoeff x v ht]
  omega

end AlgebraicCurve.Place
