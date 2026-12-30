/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerTopBasis
import StacksFrontier.RingTheory.OrderOfVanishing.ResidualCokernel

/-! # Top exterior power of the kernel of a residue-field quotient -/

@[expose] public section

open IsLocalRing
open scoped Pointwise

theorem exteriorPower.range_map_subtype_eq_maximalIdeal_smul_top {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {d : ℕ} (hd : Module.finrank R M = d)
    (N : Submodule R M) (e : (M ⧸ N) ≃ₗ[R] (R ⧸ maximalIdeal R)) :
    LinearMap.range (exteriorPower.map d N.subtype) = maximalIdeal R • ⊤ := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπN (x : M) : π • x ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply e.map_eq_zero_iff.mp
    rw [Submodule.Quotient.mk_smul, map_smul]
    exact Stacks.OrderOfVanishing.smul_residueField_eq_zero
      (Stacks.OrderOfVanishing.irreducible_mem_maximalIdeal hπ) _
  let i : M →ₗ[R] N := (LinearMap.lsmul R M π).codRestrict N hπN
  have hi : Function.Injective i := (LinearMap.lsmul_injective hπ.ne_zero).codRestrict _
  have hdN : Module.finrank R N = d :=
    (le_antisymm (Submodule.finrank_le N) (LinearMap.finrank_le_finrank_of_injective hi)).trans hd
  let b := Module.finBasisOfFinrankEq R N hdN
  let b' := Module.finBasisOfFinrankEq R M hd
  have hrange : (LinearMap.range N.subtype).map b'.equivFun.toLinearMap =
      LinearMap.range (LinearMap.toMatrix b b' N.subtype).mulVecLin := by
    rw [← LinearMap.range_comp]
    have hcomp : b'.equivFun.toLinearMap.comp N.subtype =
        (LinearMap.toMatrix b b' N.subtype).mulVecLin.comp b.equivFun.toLinearMap := by
      exact LinearMap.ext fun x => (LinearMap.toMatrix_mulVec_repr b b' N.subtype x).symm
    rw [hcomp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr b.equivFun.surjective)]
  let eMatrix := (Submodule.Quotient.equiv _ _ b'.equivFun hrange).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ N.range_subtype ≪≫ₗ e ≪≫ₗ
    (LinearEquiv.funUnique (Fin 1) R (ResidueField R)).symm
  have hlen : Module.length R (R ⧸ Ideal.span {(LinearMap.toMatrix b b' N.subtype).det}) = 1 := by
    simpa only [Nat.cast_one] using Stacks.OrderOfVanishing.length_span_det_eq_of_quotientRangeEquiv
      eMatrix
  have hdet : Ideal.span {(LinearMap.toMatrix b b' N.subtype).det} = maximalIdeal R :=
    eq_maximalIdeal
      (Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp hlen)))
  have hsmul : (maximalIdeal R : Submodule R R) = maximalIdeal R • (⊤ : Submodule R R) := by
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self]
  rw [Stacks.ExteriorPower.range_map_eq_map_span b b' N.subtype, hdet]
  conv_lhs =>
    rw [hsmul, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
