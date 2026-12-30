/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.ConstantExtension.FiniteConstantFieldFormFiberConstantsEqSingleton
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop

/-! # Descending a divisor using singleton fibers -/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_exists_finite_constantField_form_pullbackConstants_eq
open _root_.AlgebraicCurve

universe u v

namespace AlgebraicCurve.Divisor.ExistsFiniteConstantFieldFormAux

/-- A fiber meeting the support contributes at most one nonzero summand. -/
theorem mapDomain_on_fibers {X Y : Type*} (r : X → Y) (d : X →₀ ℤ)
    (single : ∀ x ∈ d.support, ∀ z, r z = r x → z = x) (z : X) :
    Finsupp.mapDomain r d (r z) = d z := by
  classical
  rw [Finsupp.mapDomain_apply_eq_sum]
  apply Finset.sum_eq_single z
  · intro x hx ne
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hx
    exact (ne (single x mem z eq.symm).symm).elim
  · intro miss
    exact Finsupp.notMem_support_iff.mp fun mem => miss (Finset.mem_filter.mpr ⟨mem, rfl⟩)

end AlgebraicCurve.Divisor.ExistsFiniteConstantFieldFormAux

open _root_.AlgebraicCurves.Places.Proofs in
open Place_exists_finite_constantField_form_fiberConstants_eq_singleton in
open AlgebraicCurve.Place.FiniteConstantFieldFormAux
  (isAlgebraic_of_forall_pow_pow_eq mem_range_of_isAlgebraic_of_constantsAreBase) in
open AlgebraicCurve.Divisor.ExistsFiniteConstantFieldFormAux in
theorem _root_.AlgebraicCurve.Divisor.exists_finite_constantField_form_pullbackConstants_eq
    (K' : Type u) (F' : Type v) [Field K'] [Field F'] [Algebra K' F']
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP K' ℓ]
    (halg : ∀ a : K', ∃ n : ℕ, 0 < n ∧ a ^ ℓ ^ n = a)
    (hfg : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K' F'] (hC : ConstantsAreBase K' F') (c : Divisor K' F') :
    ∃ (K : Type u) (F : Type v) (_ : Field K) (_ : Finite K) (_ : Field F)
      (_ : Algebra K K') (_ : Algebra K F) (_ : Algebra F F') (_ : Algebra K F')
      (_ : IsScalarTower K K' F') (_ : IsScalarTower K F F') (_ : Algebra.IsIntegral F F')
      (_ : IsCurveOver K F) (_ : Algebra.EssFiniteType K F)
      (D : Divisor K F),
        Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤ ∧
        ConstantsAreBase K F ∧
        Divisor.pullbackConstants K' F' D = c ∧ Divisor.degree D = Divisor.degree c := by
  obtain ⟨K, F, k, fin, f, i, j, a, b, t, u, integral, curve, fg, gen, constants, fiber⟩ :=
    Place.exists_finite_constantField_form_fiberConstants_eq_singleton K' F' ℓ halg hfg hC c.support
  have : Algebra.IsAlgebraic K K' := isAlgebraic_of_forall_pow_pow_eq _ _ ℓ halg
  have closed := mem_range_of_isAlgebraic_of_constantsAreBase constants
  let r := Place.restrictConstants F (K := K) (K' := K') (F' := F')
  let D := Finsupp.mapDomain r c
  have back : Divisor.pullbackConstants K' F' D = c := by
    ext w
    have unramified :=
      Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension gen closed w
    rw [Divisor.pullbackConstants_apply, unramified, Nat.cast_one, one_mul]
    refine mapDomain_on_fibers r c ?_ w
    intro x hx z e
    have mem : z ∈ Place.fiberConstants K' F' (r x) := Place.mem_fiberConstants.mpr e
    have eq : Place.fiberConstants K' F' (r x) = {x} := (fiber x hx).1
    rw [eq] at mem
    exact Finset.mem_singleton.mp mem
  have formula : ConstantFieldDegreeFormula K K' F F' :=
    constantFieldDegreeFormula_of_isConstantFieldExtension_of_isCurveOver gen closed
  exact ⟨K, F, k, fin, f, i, j, a, b, t, u, integral, curve, fg, D, gen, constants, back,
    (ConstantFieldDegreeFormula.degree_pullbackConstants (K' := K') (F' := F') D).symm.trans
      (congrArg Divisor.degree back)⟩

end AlgebraicCurves.Divisors.Proofs.Divisor_exists_finite_constantField_form_pullbackConstants_eq
end ProofImplementation
