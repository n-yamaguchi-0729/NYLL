/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.UniqueHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Residues.SumEqZeroHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Regular.FiniteFinrankPolarDifferentialsEq
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDifferentialsEqGenus

/-! # Residue coordinates on spaces of polar forms -/

@[expose] public section

namespace AlgebraicCurve

theorem Place.HasSimpleResidue.regular
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {v : Place K F} {ω : Ω[F⁄K]} (spec : v.HasSimpleResidue ω 0) :
    v.IsRegularAt ω := by
  obtain ⟨f, eq, value⟩ := spec
  refine ⟨f, ?_, eq⟩
  have pos := (v.hasValue_iff_mem_and_eq_or_ord_sub_pos _ _).mp value |>.2
  rw [map_zero, sub_zero] at pos
  by_cases hf : f = 0
  · rw [hf]
    exact zero_mem _
  have h := pos.resolve_left (mul_ne_zero v.uniformizer_ne_zero hf)
  rw [v.ord_mul v.uniformizer_ne_zero hf, v.ord_uniformizer] at h
  exact v.integral_iff_order.mpr (by omega)

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (Place K F))

/-- Traced local residues give a linear map on polar forms, without making
a choice of a residue value for each differential. -/
noncomputable def polarResidues :
    ↥(polarDifferentials K F S) →ₗ[K] (Place K F → K) :=
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  LinearMap.pi fun v =>
    (Algebra.trace K v.ResidueField).comp
      (v.localResidue.comp ((v.parameterEquiv.symm.toLinearMap.restrictScalars K).comp
        (polarDifferentials K F S).subtype))

omit [HasCanonicalDivisor (K := K) (F := F)] in
theorem polarResidues_eq (ω : ↥(polarDifferentials K F S)) {v : Place K F} {a : K}
    (value : v.HasSimpleResidue ω.val a) : polarResidues S ω v = a := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  obtain ⟨f, eq, hf⟩ := value
  change Algebra.trace K v.ResidueField (v.localResidue (v.differentialCoeff ω.val)) = a
  rw [v.differentialCoeff_unique eq, v.localResidue_simplePole f hf.mem, hf.residue_eq,
    Algebra.trace_algebraMap, show Module.finrank K v.ResidueField = 1 from
      IsCurveOver.deg_eq_one_of_isAlgClosed v, one_smul]

theorem polarResidues_spec (ω : ↥(polarDifferentials K F S)) (v : Place K F) :
    v.HasSimpleResidue ω.val (polarResidues S ω v) := by
  obtain ⟨a, ha, _⟩ := existsUnique_hasSimpleResidue_of_hasSimplePoleAt v ω.val
    (hasSimplePoleAt_of_mem_polarDifferentials ω.property v)
  rw [polarResidues_eq S ω ha]
  exact ha

theorem polarResidues_zero_iff (ω : ↥(polarDifferentials K F S)) (v : Place K F) :
    polarResidues S ω v = 0 ↔ v.IsRegularAt ω.val := by
  constructor
  · intro zero
    have spec := polarResidues_spec S ω v
    rw [zero] at spec
    exact spec.regular
  · rintro ⟨f, hf, eq⟩
    apply polarResidues_eq
    rw [eq]
    exact Place.hasSimpleResidue_zero_of_mem hf

theorem polarResidues_sum (ω : ↥(polarDifferentials K F S)) :
    ∑ v ∈ S, polarResidues S ω v = 0 :=
  sum_eq_zero_of_forall_hasSimpleResidue_of_mem_polarDifferentials S ω.val ω.property _
    (fun v _ => polarResidues_spec S ω v)

theorem polarResidues_ker (ω : ↥(polarDifferentials K F S)) :
    polarResidues S ω = 0 ↔ ω.val ∈ regularDifferentials K F := by
  rw [funext_iff, mem_regularDifferentials_iff]
  exact forall_congr' fun v => polarResidues_zero_iff S ω v

omit [IsAlgClosed K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
  [HasCanonicalDivisor (K := K) (F := F)] in
/-- Two zero-sum functions agreeing away from one point agree there as well. -/
private theorem recover_omitted [DecidableEq (Place K F)] {p : Place K F} (hp : p ∈ S)
    {a b : Place K F → K} (ha : ∑ v ∈ S, a v = 0) (hb : ∑ v ∈ S, b v = 0)
    (agree : ∀ v ∈ S.erase p, a v = b v) : ∀ v ∈ S, a v = b v := by
  intro v hv
  by_cases eq : v = p
  · subst v
    rw [← Finset.sum_erase_add _ _ hp, Finset.sum_congr rfl agree] at ha
    rw [← Finset.sum_erase_add _ _ hp] at hb
    exact add_left_cancel (ha.trans hb.symm)
  · exact agree v (Finset.mem_erase.mpr ⟨eq, hv⟩)

end

theorem exists_mem_polarDifferentials_forall_hasSimpleResidue_of_sum_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (AlgebraicCurve.Place K F))
    (r : AlgebraicCurve.Place K F → K) (hr : ∑ v ∈ S, r v = 0) :
    ∃ ω ∈ AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F)),
      ∀ v ∈ S, v.HasSimpleResidue ω (r v) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · exact ⟨0, Submodule.zero_mem _, fun v hv => (Finset.notMem_empty v hv).elim⟩
  obtain ⟨p, hp⟩ := nonempty
  let P := polarDifferentials K F S
  let project : P →ₗ[K] (↥(S.erase p) → K) :=
    LinearMap.pi fun v => (LinearMap.proj v.val).comp (polarResidues S)
  have kernel : (LinearMap.ker project).map P.subtype = regularDifferentials K F := by
    ext ω
    constructor
    · rintro ⟨η, hη, rfl⟩
      apply (polarResidues_ker S η).mp
      have vanish := recover_omitted S hp (polarResidues_sum S η)
        (b := 0) (by simp only [Pi.zero_apply, Finset.sum_const_zero])
        (fun v hv => congrFun (LinearMap.mem_ker.mp hη) ⟨v, hv⟩)
      funext v
      by_cases hv : v ∈ S
      · exact vanish v hv
      · exact (polarResidues_zero_iff S η v).mpr ((η.property v).1 hv)
    · intro hω
      let η : P := ⟨ω, regularDifferentials_le_polarDifferentials S hω⟩
      refine ⟨η, LinearMap.mem_ker.mpr ?_, rfl⟩
      funext v
      exact congrFun ((polarResidues_ker S η).mpr hω) v.val
  obtain ⟨fin, dim⟩ := finite_and_finrank_polarDifferentials_eq S ⟨p, hp⟩
  have : Module.Finite K P := fin
  have rank := project.finrank_range_add_finrank_ker
  have eq := (Submodule.equivMapOfInjective P.subtype P.subtype_injective
    (LinearMap.ker project)).finrank_eq
  rw [kernel, (finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)).2] at eq
  change Module.finrank K P = genus K F + S.card - 1 at dim
  have surj : Function.Surjective project := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hp]
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨p, hp⟩)
    omega
  obtain ⟨η, matchValues⟩ := surj fun v => r v.val
  have agree := recover_omitted S hp (polarResidues_sum S η) hr
    (fun v hv => congrFun matchValues ⟨v, hv⟩)
  refine ⟨η, η.property, fun v hv => ?_⟩
  rw [← agree v hv]
  exact polarResidues_spec S η v

end AlgebraicCurve
