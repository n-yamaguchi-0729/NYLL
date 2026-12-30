/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.RingTheory.Localization.IsLocalizationAtPrimeSurjectiveKerPiSpanMulQuotient
public import Nyll.SchemeTheory.FunctionFields.SectionRanges
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks
import StacksFrontier.RingTheory.Jacobson.HilbertNullstellensatz

/-! # Local classes of a finite birational algebra on an affine curve

Use the Nullstellensatz to identify the residue fields, and recover the kernel
by extending functions regular at all the points of the open.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace AlgebraicCurve

private theorem closed_stalk_spans {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C]
    (points : ∀ z : C, z = genericPoint C ∨ IsClosed ({z} : Set C))
    (U : C.Opens) [Nonempty U] :
    let := (baseToFunctionField c).toAlgebra
    (⨅ z : {z : C // z ∈ U ∧ IsClosed ({z} : Set C)},
      Submodule.span k (Set.range (algebraMap (C.presheaf.stalk z.val) C.functionField))) =
      Submodule.span k (Set.range (C.germToFunctionField U)) := by
  intro coeff
  apply le_antisymm
  · intro f hf
    refine Submodule.subset_span
      (exists_germToFunctionField_eq_of_forall_mem_range C U f fun x => ?_)
    obtain ⟨z, hz⟩ := x
    rcases points z with rfl | closed
    · refine ⟨f, ?_⟩
      change (C.presheaf.stalkSpecializes (specializes_refl _)).hom f = f
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    · let j := algebraMap (C.presheaf.stalk z) C.functionField
      let W : Submodule k C.functionField :=
        { j.range.toAddSubmonoid with
          smul_mem' := fun a _ h => by
            rw [Algebra.smul_def]
            exact j.range.mul_mem
              ⟨_, (baseToFunctionField_apply_eq_algebraMap_stalk c z a).symm⟩ h }
      have le : Submodule.span k (Set.range j) ≤ W := Submodule.span_le.mpr (fun _ h => h)
      exact le ((Submodule.mem_iInf _).mp hf ⟨z, hz, closed⟩)
  · refine le_iInf fun z => Submodule.span_mono ?_
    rw [range_germToFunctionField_eq_iInter C U]
    exact Set.iInter_subset _ (⟨z.val, z.property.1⟩ : U)

private theorem maximal_on_chart {C : Scheme.{u}} [IsIntegral C]
    (points : ∀ z : C, z = genericPoint C ∨ IsClosed ({z} : Set C))
    {U : C.Opens} [Nonempty U] (aff : IsAffineOpen U) (mem : genericPoint C ∈ U)
    (p : Ideal Γ(C, U)) (hp : p.IsPrime) (nz : p ≠ ⊥) : p.IsMaximal := by
  let q : PrimeSpectrum Γ(C, U) := ⟨p, hp⟩
  have inside : aff.fromSpec q ∈ (U : Set C) := by
    rw [← aff.range_fromSpec]
    exact Set.mem_range_self _
  let z : U := ⟨aff.fromSpec q, inside⟩
  have eq : aff.primeIdealOf z = q :=
    aff.fromSpec.isOpenEmbedding.injective (aff.fromSpec_primeIdealOf z)
  have closed : IsClosed ({z.val} : Set C) := by
    apply (points z.val).resolve_left
    intro h
    have same : z = ⟨genericPoint C, mem⟩ := Subtype.ext h
    rw [same, aff.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine] at eq
    exact nz (congrArg PrimeSpectrum.asIdeal eq.symm)
  have maximal := aff.primeIdealOf_isMaximal_of_isClosed z closed
  rw [eq] at maximal
  exact maximal

theorem surjective_and_ker_pi_span_mul_quotient_of_finite
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hpts : ∀ z : C, z = genericPoint C ∨ IsClosed ({z} : Set C))
    (U : C.Opens) [Nonempty U] (hUaff : IsAffineOpen U) (hU : genericPoint C ∈ U)
    (B : Subalgebra Γ(C, U) C.functionField) (hB : Module.Finite Γ(C, U) B) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    let Bz : C → Submodule k C.functionField := fun z =>
      Submodule.span k ((B : Set C.functionField) * Set.range (algebraMap (C.presheaf.stalk z)
        C.functionField))
    let Q : C → Type u := fun z =>
      ↥(Bz z) ⧸ (Submodule.span k (Set.range (algebraMap (C.presheaf.stalk z)
        C.functionField))).comap (Bz z).subtype
    let φ : ↥(Submodule.span k (B : Set C.functionField)) →ₗ[k]
        ((z : {z : C // z ∈ U ∧ IsClosed ({z} : Set C)}) → Q z.val) :=
      LinearMap.pi fun z =>
        (Submodule.mkQ ((Submodule.span k
          (Set.range (algebraMap (C.presheaf.stalk z.val) C.functionField))).comap
          (Bz z.val).subtype)).comp (Submodule.inclusion (Submodule.span_mono
        (fun b hb => Set.mem_mul.mpr ⟨b, hb, 1, ⟨1, map_one _⟩, mul_one b⟩)))
    Function.Surjective φ ∧
      LinearMap.ker φ = (Submodule.span k (Set.range (C.presheaf.germ U (genericPoint C)
        hU).hom)).comap
        (Submodule.span k (B : Set C.functionField)).subtype ∧
      {z : {z : C // z ∈ U ∧ IsClosed ({z} : Set C)} | Nontrivial (Q z.val)}.Finite ∧
      ∀ z : {z : C // z ∈ U ∧ IsClosed ({z} : Set C)}, FiniteDimensional k (Q z.val) := by
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  intro Bz Q φ
  let : Algebra k Γ(C, U) := c.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(C, U) :=
    SchemeTheory.LocalGeometry.SmoothnessDefect.finiteType_sectionsAlgebra c U hUaff
  have : IsScalarTower k Γ(C, U) C.functionField :=
    SchemeTheory.LocalGeometry.SmoothnessDefect.sectionsAlgebra_isScalarTower c U
      (genericPoint C) hU
  have : IsNoetherianRing Γ(C, U) := Algebra.FiniteType.isNoetherianRing k _
  have : IsFractionRing Γ(C, U) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C U hUaff
  have residue (m : Ideal Γ(C, U)) (hm : m.IsMaximal) :
      Function.Surjective (algebraMap k (Γ(C, U) ⧸ m)) := by
    let : Field (Γ(C, U) ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (Γ(C, U) ⧸ m) :=
      Stacks.HilbertNullstellensatz.module_finite_quotient_of_finiteType k _ m
    exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(C, U) ⧸ m)).2
  let P (z : C) := z ∈ U ∧ IsClosed ({z} : Set C)
  let point (z : Subtype P) : U := ⟨z.val, z.property.1⟩
  let ideal (z : Subtype P) := (hUaff.primeIdealOf (point z)).asIdeal
  have : ∀ z, (ideal z).IsMaximal := fun z =>
    hUaff.primeIdealOf_isMaximal_of_isClosed (point z) z.property.2
  have distinct : Function.Injective ideal := by
    intro x y eq
    have same : hUaff.primeIdealOf (point x) = hUaff.primeIdealOf (point y) := PrimeSpectrum.ext eq
    apply Subtype.ext
    exact (hUaff.fromSpec_primeIdealOf (point x)).symm.trans
      ((congrArg hUaff.fromSpec.base same).trans (hUaff.fromSpec_primeIdealOf (point y)))
  let : ∀ z : Subtype P, Algebra Γ(C, U) (C.presheaf.stalk z.val) :=
    fun z => C.presheaf.algebra_section_stalk (point z)
  have : ∀ z : Subtype P, IsScalarTower Γ(C, U) (C.presheaf.stalk z.val) C.functionField :=
    fun z => functionField_isScalarTower C U (point z)
  have : ∀ z : Subtype P, IsLocalization.AtPrime (C.presheaf.stalk z.val) (ideal z) :=
    fun z => hUaff.isLocalization_stalk (point z)
  obtain ⟨onto, ker, support, localFinite⟩ :=
    IsLocalization.AtPrime.surjective_and_ker_pi_span_mul_quotient_of_moduleFinite
      k C.functionField (maximal_on_chart hpts hUaff hU) residue P
      (fun z => C.presheaf.stalk z) ideal distinct B hB
  exact ⟨onto, ker.trans (congrArg (fun W : Submodule k C.functionField =>
    W.comap (Submodule.span k (B : Set C.functionField)).subtype)
    (closed_stalk_spans c hpts U)), support, localFinite⟩

end AlgebraicCurve
