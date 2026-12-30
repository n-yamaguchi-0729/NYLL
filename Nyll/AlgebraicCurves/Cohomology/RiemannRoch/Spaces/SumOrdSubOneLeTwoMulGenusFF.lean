/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SumOrdDiffDLeTwoMulGenusFF
public import Nyll.AlgebraicCurves.Places.Differentials.OrdSubOneLeOrdDiffDPerfectField
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental

/-! # Ramification over finite values via translation of the parameter -/

public section

namespace AlgebraicCurve

open KaehlerDifferential

theorem sum_ord_sub_one_le_two_mul_genusFF_of_isSeparable
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F)
    (T : Finset (Place k F)) (a : Place k F → k)
    (hT : ∀ P ∈ T, 0 < P.ord (x - algebraMap k F (a P)))
    (Tinf : Finset (Place k F)) (hTinf : ∀ P ∈ Tinf, P.ord x < 0) :
    ∑ P ∈ T, (P.ord (x - algebraMap k F (a P)) - 1) + ∑ P ∈ Tinf, (-P.ord x - 1) ≤
      2 * (genusFF k F : ℤ) - 2 +
        2 * (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F : ℤ) := by
  have regular : ∀ P ∈ T, 0 ≤ P.ord x := by
    intro P hP
    apply P.ord_nonneg_of_mem
    exact sub_add_cancel x (algebraMap k F (a P)) ▸
      P.toValuationSubring.add_mem _ _ (P.mem_toValuationSubring_of_ord_nonneg (hT P hP).le)
        (P.algebraMap_mem' (a P))
  apply le_trans _ (sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable k x hx hfin hsep
    T regular Tinf hTinf)
  refine add_le_add (Finset.sum_le_sum ?_) le_rfl
  intro P _
  have : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F := hfin
  have : Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F := hsep
  have nz : D k F (x - algebraMap k F (a P)) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact D_ne_zero_of_transcendental k x hx
  simpa only [map_sub, Derivation.map_algebraMap, sub_zero] using
    Place.ord_sub_one_le_ordDiff_D_of_perfectField (K := k) x P nz

end AlgebraicCurve
