/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Places.ValuationRings.MemIntegralClosureIffPlace
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermMemLSpaceOnSetOfCentreZero
import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect

/-! # Regular functions above an affine open

For curves over an algebraically closed field, containment of a stalk in a
place already implies domination. Indeed the map on residues is onto from
the constants alone. This allows us to test integrality using only ring
containment, both on an open chart and at an individual point.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]

namespace RegularSections

theorem span_integral {K A : Type u} [Field K] [Algebra k K] [IsCurveOver k K]
    [Algebra.EssFiniteType k K] [CommRing A] [Algebra A K]
    (S : Set (Place k K)) (constants : ∀ x : k, algebraMap k K x ∈ (algebraMap A K).range)
    (test : ∀ v, v ∈ S ↔ ∀ t : A, algebraMap A K t ∈ v.toValuationSubring) :
    lSpaceOn S 0 = Submodule.span k (integralClosure A K : Set K) := by
  let i := algebraMap A K
  let R : Subalgebra k K := { i.range with algebraMap_mem' := constants }
  let : Algebra A R := i.rangeRestrict.toAlgebra
  have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A R := Algebra.isIntegral_of_surjective i.rangeRestrict_surjective
  have criterion (f : K) : f ∈ lSpaceOn S 0 ↔ IsIntegral A f := by
    rw [mem_lSpaceOn_iff]
    simp only [zero_apply, WithZero.exp_zero, ← Place.mem_iff_adicValuation_le_one]
    constructor
    · intro hf
      apply isIntegral_trans (A := R) f
      apply (mem_integralClosure_iff_forall_place R f).mpr
      exact fun v incl => hf v ((test v).mpr fun t => incl ⟨t, rfl⟩)
    · intro hf v hv
      apply (mem_integralClosure_iff_forall_place R f).mp (hf.tower_top (A := R)) v
      rintro _ ⟨t, rfl⟩
      exact (test v).mp hv t
  exact le_antisymm (fun f hf => Submodule.subset_span ((criterion f).mp hf))
    (Submodule.span_le.mpr fun f hf => (criterion f).mpr hf)

omit [IsAlgClosed k] in
theorem constants (c : C ⟶ Spec (CommRingCat.of k)) (U : C.Opens) [Nonempty U] :
    let := (baseToFunctionField c).toAlgebra
    ∀ x : k, algebraMap k C.functionField x ∈ (algebraMap Γ(C, U) C.functionField).range := by
  intro baseAlg
  let : Algebra k Γ(C, U) := c.sectionsAlgebra U
  obtain ⟨z⟩ := ‹Nonempty U›
  have hη := ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
    ⟨z.val, Set.mem_univ _, z.property⟩
  have : IsScalarTower k Γ(C, U) C.functionField :=
    SchemeTheory.LocalGeometry.SmoothnessDefect.sectionsAlgebra_isScalarTower c U _ hη
  exact fun x => ⟨_, (IsScalarTower.algebraMap_apply k Γ(C, U) C.functionField x).symm⟩

variable [Algebra k C.functionField] [IsCurveOver k C.functionField]

theorem dominates (z : C) (v : Place k C.functionField)
    (hc : ∀ x : k, algebraMap k C.functionField x ∈
      (algebraMap (C.presheaf.stalk z) C.functionField).range)
    (h : ∀ t, algebraMap (C.presheaf.stalk z) C.functionField t ∈ v.toValuationSubring) :
    v ∈ stalkCentres k z := by
  let ρ := (algebraMap (C.presheaf.stalk z) C.functionField).codRestrict v.toValuationSubring h
  let e := (residue v.toValuationSubring).comp ρ
  have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨x, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := v.ResidueField)).2 y
    obtain ⟨t, ht⟩ := hc x
    have eq : ρ t = algebraMap k v.toValuationSubring x := Subtype.ext ht
    exact ⟨t, (congrArg (residue _) eq).trans
      (IsScalarTower.algebraMap_apply k v.toValuationSubring v.ResidueField x).symm⟩
  have ker := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective e onto)
  intro t
  have le := v.adicValuation_le_one_of_mem (h t)
  refine ⟨le, fun ht => lt_of_le_of_ne le fun eq => ?_⟩
  rw [← ker] at ht
  have mem : ρ t ∈ maximalIdeal v.toValuationSubring := by
    rw [← residue_eq_zero_iff]
    exact ht
  exact notMem_maximalIdeal.mpr ((v.adicValuation_coe_eq_one_iff (ρ t)).mp eq) mem

omit [IsAlgClosed k] [IsCurveOver k C.functionField] in
theorem stalk_constants (U : C.Opens) [Nonempty U]
    (hc : ∀ x : k, algebraMap k C.functionField x ∈ (algebraMap Γ(C, U) C.functionField).range)
    (z : C) (hz : z ∈ U) (x : k) :
    algebraMap k C.functionField x ∈ (algebraMap (C.presheaf.stalk z) C.functionField).range := by
  obtain ⟨a, ha⟩ := hc x
  exact ⟨_, (C.algebraMap_germ_eq_germToFunctionField hz a).trans ha⟩

end RegularSections

open RegularSections

theorem lSpaceOn_setOf_exists_centre_eq_span_integralClosure
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hK : let := (AlgebraicCurve.baseToFunctionField c).toAlgebra; IsCurveOver k C.functionField)
    (U : C.Opens) [Nonempty U] (hUaff : IsAffineOpen U) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    lSpaceOn (centresOn k U) 0 =
      Submodule.span k (integralClosure Γ(C, U) C.functionField : Set C.functionField) := by
  let := (baseToFunctionField c).toAlgebra
  have : IsCurveOver k C.functionField := hK
  have := essFiniteType_functionField c
  refine span_integral _ (constants c U) fun v => ⟨?_, ?_⟩
  · rintro ⟨z, hz, hv⟩ t
    change C.germToFunctionField U t ∈ _
    rw [← C.algebraMap_germ_eq_germToFunctionField hz t]
    exact v.mem_iff_adicValuation_le_one.mpr (hv _).1
  · intro incl
    let i := (algebraMap Γ(C, U) C.functionField).codRestrict v.toValuationSubring incl
    let p := PrimeSpectrum.comap i (closedPoint v.toValuationSubring)
    let z := hUaff.fromSpec p
    have hz : z ∈ U := by
      have mem : z ∈ Set.range hUaff.fromSpec := ⟨p, rfl⟩
      rwa [hUaff.range_fromSpec] at mem
    refine ⟨z, hz, dominates z v (stalk_constants U (constants c U) z hz) ?_⟩
    let := C.presheaf.algebra_section_stalk (⟨z, hz⟩ : U)
    have : IsLocalization.AtPrime (C.presheaf.stalk z) p.asIdeal :=
      hUaff.isLocalization_stalk' p hz
    have : IsScalarTower Γ(C, U) (C.presheaf.stalk z) C.functionField :=
      functionField_isScalarTower (U := U) (x := ⟨z, hz⟩)
    intro t
    obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj p.asIdeal.primeCompl t
    have unit : IsUnit (i b) := notMem_maximalIdeal.mp b.property
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp unit
    have inv : algebraMap Γ(C, U) C.functionField b * (r : C.functionField) = 1 :=
      congrArg Subtype.val hr
    have rel := congrArg (algebraMap (C.presheaf.stalk z) C.functionField) eq
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at rel
    have fact : algebraMap (C.presheaf.stalk z) C.functionField t =
        algebraMap Γ(C, U) C.functionField a * (r : C.functionField) := by
      rw [← rel, mul_assoc, inv, mul_one]
    rw [fact]
    exact mul_mem (incl a) r.property

end AlgebraicCurve
