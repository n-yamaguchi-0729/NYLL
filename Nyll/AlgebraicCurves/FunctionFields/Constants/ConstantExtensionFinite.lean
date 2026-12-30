/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.Finite.Extension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveIffTranscendentalFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentAlgebraMap
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpacePullbackConstantsEqSpan
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.SchemeTheory.RingTheory.FieldExtensions.SeparableConstantsTensor
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Extending a curve over a finite field

Take the degree-`r` extension of the constants and tensor with the given field. The separable
tensor criterion makes the result a field. The pullback formula for the zero divisor then
identifies all global functions with the new constants.
-/

public section

namespace AlgebraicCurve

open IntermediateField
open scoped TensorProduct

universe u v

open AlgebraicCurves.FunctionFields.Proofs
open LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic.LdCab

private theorem constants_after_extension {k L F T : Type*} [Field k] [Field L]
    [Field F] [Field T] [Algebra k L] [Algebra k F] [Algebra F T] [Algebra L T]
    [Algebra k T] [IsScalarTower k F T] [IsScalarTower k L T]
    [Algebra.IsAlgebraic k L] [Algebra.IsSeparable k L] [Algebra.IsIntegral F T]
    [IsCurveOver L T] (h : ConstantsAreBase k F)
    (gen : Algebra.adjoin F (Set.range (algebraMap L T)) = ⊤) :
    ConstantsAreBase L T := by
  have : HasPrincipalDivisors L T := IsCurveOver.hasPrincipalDivisors
  have formula := lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension (K := k)
    gen (mem_range_of_isAlgebraic h) (0 : Divisor k F)
  rw [map_zero, h] at formula
  refine le_antisymm ?_ ?_
  · rw [formula, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    refine ⟨algebraMap k L c, ?_⟩
    change algebraMap L T (algebraMap k L c) = algebraMap F T (algebraMap k F c)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

private theorem curve_after_extension {k L F T : Type*} [Field k] [Field L]
    [Field F] [Field T] [Algebra k L] [Algebra k F] [Algebra F T] [Algebra L T]
    [Algebra k T] [IsScalarTower k F T] [IsScalarTower k L T]
    [PerfectField k] [PerfectField L] [Algebra.IsIntegral k L]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] [Module.Finite F T] :
    IsCurveOver L T ∧ Algebra.EssFiniteType L T := by
  obtain ⟨x, hx, hd, -⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := F)
  let t := algebraMap F T x
  have ht : Transcendental k t := (transcendental_algebraMap_iff (algebraMap F T).injective).mpr hx
  have tr : Transcendental L t := fun h => ht (isIntegral_trans _ h.isIntegral).isAlgebraic
  have fd : FiniteDimensional k⟮t⟯ T := finiteDimensional_adjoin_algebraMap x hd
  have sub : k⟮t⟯ ≤ L⟮t⟯.restrictScalars k :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L t)
  let i := (algebraMap k⟮t⟯ T).codRestrict L⟮t⟯.toSubring (fun z => sub z.property)
  have comp : ((algebraMap L⟮t⟯ T).comp i).Finite := RingHom.finite_algebraMap.mpr fd
  have dim : FiniteDimensional L⟮t⟯ T :=
    RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite comp)
  exact ⟨isCurveOver_of_transcendental_of_perfectField tr dim,
    essFiniteType_of_finiteDimensional_adjoin_simple dim⟩

theorem _root_.AlgebraicCurve.exists_constantFieldExtension_of_finite
    (k : Type u) (F : Type v) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) (r : ℕ) (hr : 0 < r) :
    ∃ (k' : Type u) (F' : Type (max u v)) (_ : Field k') (_ : Finite k') (_ : Field F')
      (_ : Algebra k k') (_ : Algebra k' F') (_ : Algebra k F') (_ : Algebra F F')
      (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F') (_ : FiniteDimensional F F')
      (_ : AlgebraicCurve.IsCurveOver k' F') (_ : Algebra.EssFiniteType k' F'),
      Module.finrank k k' = r ∧
        Algebra.adjoin F (Set.range (algebraMap k' F')) = ⊤ ∧
          AlgebraicCurve.ConstantsAreBase k' F' := by
  classical
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : NeZero r := ⟨hr.ne'⟩
  let C := FiniteField.Extension k (ringChar k) r
  let L := ULift.{u} C
  let e : L ≃ₗ[k] C := ULift.moduleEquiv
  have deg : Module.finrank k L = r :=
    e.finrank_eq.trans (FiniteField.finrank_extension k (ringChar k) r)
  have : Module.Finite k L := e.symm.finiteDimensional
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let T := F ⊗[k] L
  let : Field T :=
    (Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range
      k F L (fun y hy => mem_range_of_isAlgebraic hC y hy.isIntegral.isAlgebraic)).toField
  let : Algebra L T := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k L T := Algebra.TensorProduct.right_isScalarTower
  have gen : Algebra.adjoin F (Set.range (algebraMap L T)) = ⊤ := by
    have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := F)
      (Set.univ : Set L) (Algebra.adjoin_univ k L)
    rw [Set.image_univ] at h
    exact h
  obtain ⟨curve, ess⟩ := curve_after_extension (k := k) (L := L) (F := F) (T := T)
  exact ⟨L, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, curve, ess,
    deg, gen, constants_after_extension hC gen⟩

end AlgebraicCurve
