/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpacePullbackConstantsEqSpan
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpaceMapDomainSubsetSpanImageLSpace
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1

/-! # Genus and cofinal families of divisors

For a section space write its defect as degree minus dimension. The defect
is monotone, so a cofinal family detects its supremum. If it is unbounded
the adelic quotient cannot be finite dimensional, and its finrank is zero.
This comparison applies without requiring the ground field to be perfect.
-/

public section

namespace AlgebraicCurve

open Module
open AlgebraicCurves.Cohomology.SubmoduleLayers
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve
  (finrank_adeleBddSup_quotient adeleBddPrincipal_eq_comap adeleBdd_sup_globalSub_le_adeleSpace)
open AlgebraicCurves.Places.Proofs
open Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver.ProofAuxWs12

private theorem layer_bound {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (A : Submodule k V) {B C : Submodule k V} (inc : B ≤ C) [Module.Finite k (Layer A C)] :
    finrank k (Layer A B) ≤ finrank k (Layer A C) := by
  let p := (A.comap C.subtype).mkQ.comp (Submodule.inclusion inc)
  have ker : LinearMap.ker p = A.comap B.subtype := by
    unfold p
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  let e : Layer A B ≃ₗ[k] LinearMap.range p :=
    (Submodule.quotEquivOfEq _ _ ker.symm).trans p.quotKerEquivRange
  exact e.finrank_eq.le.trans (LinearMap.range p).finrank_le

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

private theorem genus_empty [IsEmpty (Place K F)] : genusFF K F = 0 := by
  unfold genusFF
  rw [← indexOfSpecialty_eq_finrank_H1, indexOfSpecialty_eq]
  exact finrank_zero_of_subsingleton

variable [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]

private theorem genus_unbounded (unbounded : ¬ RiemannGenusBounded K F) : genusFF K F = 0 := by
  unfold genusFF
  rw [← indexOfSpecialty_eq_finrank_H1, indexOfSpecialty_eq, adeleBddPrincipal_eq_comap]
  let A := adeleBdd (0 : Divisor K F) ⊔ globalSub K F
  let C := adeleSpace K F
  change finrank K (Layer A C) = 0
  by_contra nz
  have : Module.Finite K (Layer A C) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero nz)
  apply unbounded
  refine ⟨finrank K (Layer A C), fun D => ?_⟩
  let E := D ⊔ 0
  have := finiteDimensional_lSpace E
  have upper := layer_bound A (C := C) (adeleBdd_sup_globalSub_le_adeleSpace E)
  have piece := (finrank_adeleBddSup_quotient (le_sup_right : 0 ≤ E)).2
  rw [map_zero] at piece
  have lower := ell_sub_ell_le_degree_sub_degree (le_sup_left : D ≤ E)
  unfold A C at upper ⊢
  unfold E at upper
  omega

end

section

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
  [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K' F']

theorem genusFF_eq_of_separable_constants_of_degree
    (gen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (closed : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (degree : ∀ D : Divisor K F, (Divisor.pullbackConstants K' F' D).degree = D.degree) :
    genusFF K' F' = genusFF K F := by
  classical
  cases isEmpty_or_nonempty (Place K F) with
  | inl empty =>
    have : IsEmpty (Place K' F') := ⟨fun w => isEmptyElim (w.restrictConstants F (K := K))⟩
    rw [genus_empty, genus_empty]
  | inr places =>
    obtain ⟨W, _⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
      gen closed places.some
    have : Nonempty (Place K' F') := ⟨W⟩
    have := finiteDimensional_lSpace_zero K F
    let pull := Divisor.pullbackConstants K' F' (K := K) (F := F)
    have preserved (D : Divisor K F) :
        FiniteDimensional K' (LSpace (pull D)) ∧ ell (pull D) = ell D := by
      have := finiteDimensional_lSpace D
      let b := Module.finBasis K (LSpace D)
      let u := (IsScalarTower.toAlgHom K F F').toLinearMap.comp (LSpace D).subtype
      let y := fun i => u (b i)
      have li : LinearIndependent K' y :=
        linearIndependent_of_disjoint_images K F K' F'
          (disjoint_constant_images K F K' F' closed)
          (b.linearIndependent.map' (LSpace D).subtype (Submodule.ker_subtype _))
      have eq : LSpace (pull D) = Submodule.span K' (Set.range y) := by
        unfold pull
        rw [lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension gen closed]
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
        · rintro _ ⟨f, hf, rfl⟩
          exact mem_span_mapped_basis (L := K') b u ⟨f, hf⟩
        · rintro _ ⟨i, rfl⟩
          exact ⟨_, (b i).property, rfl⟩
      unfold ell
      rw [eq, finrank_span_eq_card li, Fintype.card_fin]
      exact ⟨FiniteDimensional.span_of_finite K' (Set.finite_range y), rfl⟩
    have zero := preserved 0
    rw [map_zero] at zero
    have := zero.1
    have cofinal (E : Divisor K' F') : ∃ D : Divisor K F, E ≤ pull D := by
      induction E using Finsupp.induction_linear with
      | zero => exact ⟨0, (map_zero pull).ge⟩
      | add _ _ ha hb =>
        obtain ⟨a, h⟩ := ha
        obtain ⟨b, k⟩ := hb
        exact ⟨a + b, by rw [map_add]; exact add_le_add h k⟩
      | single w n =>
        refine ⟨Finsupp.single (w.restrictConstants F (K := K)) |n|, fun q => ?_⟩
        unfold pull
        rw [Divisor.pullbackConstants_apply,
          Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension gen closed,
          Nat.cast_one, one_mul]
        by_cases e : q = w
        · subst q
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          exact le_abs_self _
        · rw [Finsupp.single_eq_of_ne e]
          rw [Finsupp.single_apply]
          split
          · exact abs_nonneg n
          · exact le_rfl
    by_cases bounded : RiemannGenusBounded K F
    · obtain ⟨γ, D, hit⟩ := exists_riemannGenusReachedAt_of_bounded bounded
      have top : RiemannGenusReachedAt γ (pull D) := by
        refine ⟨(preserved D).1, ?_, fun E => ?_⟩
        · rw [(preserved D).2]
          exact (congrArg (fun n : ℤ => n - ell D) (degree D)).trans hit.eq
        · obtain ⟨A, le⟩ := cofinal E
          have := (preserved A).1
          have cmp := ell_sub_ell_le_degree_sub_degree le
          have deg : (pull A).degree = A.degree := degree A
          rw [deg, (preserved A).2] at cmp
          have := hit.isMax A
          omega
      have base := (indexOfSpecialty_eq_of_genusReached hit 0).2
      have ext := (indexOfSpecialty_eq_of_genusReached top 0).2
      rw [indexOfSpecialty_eq_finrank_H1, map_zero] at base ext
      rw [zero.2] at ext
      unfold genusFF
      omega
    · have unbounded : ¬ RiemannGenusBounded K' F' := by
        rintro ⟨n, h⟩
        apply bounded
        refine ⟨n, fun D => ?_⟩
        have bound := h (pull D)
        have deg : (pull D).degree = D.degree := degree D
        rwa [deg, (preserved D).2] at bound
      rw [genus_unbounded unbounded, genus_unbounded bounded]

end

theorem genusFF_eq_of_constantFieldExtension_of_finiteDimensional
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range) :
    AlgebraicCurve.genusFF K' F' = AlgebraicCurve.genusFF K F := by
  classical
  apply genusFF_eq_of_separable_constants_of_degree hgen hconst
  intro D
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add A B ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single v n =>
    rw [Divisor.pullbackConstants_single, map_sum, Divisor.degree_single,
      ← ConstFieldDeg.sum_deg_fiberConstants_eq hgen hconst v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Divisor.degree_single,
      Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension hgen hconst w,
      Nat.cast_one, mul_one]

end AlgebraicCurve
