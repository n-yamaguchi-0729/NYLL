/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction

/-! # Evaluation on the finite chart of the glued model -/

public section

open CategoryTheory AlgebraicGeometry IntermediateField AlgebraicCurve

namespace AlgebraicCurve.CurveModel

universe u

/-- The complement of the centre supplies exactly the allowed denominators. -/
theorem chartValueAtCentre
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
    [FiniteDimensional K⟮t⟯ L]
    (A : Subalgebra K L) (i : ↥A →ₐ[K] ↥(chartRing K ({t, t⁻¹} : Set L)))
    (hi : ∀ a : A, (i a : L) = a)
    (ιA : Spec (CommRingCat.of ↥A) ⟶ glued K t) [IsOpenImmersion ιA]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom i.toRingHom))]
    (comm : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ιA = ιU K t)
    (P : closedPoints (glued K t) → Place K L)
    (hPst : ∀ x : closedPoints (glued K t),
      (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
          (algebraMap ((glued K t).presheaf.stalk x.val) (glued K t).functionField)).range =
        (P x).toValuationSubring.toSubring)
    (χ : ↥A →ₐ[K] K) (z : closedPoints (glued K t))
    (hz : z.val = ιA.base ((Spec.map (CommRingCat.ofHom χ.toRingHom)).base
      (IsLocalRing.closedPoint K))) (c : ↥A) :
    (c : L) ∈ (P z).toValuationSubring ∧
      (c : L) - algebraMap K L (χ c) ∈ (P z).toValuationSubring.nonunits := by
  let p := (Spec.map (CommRingCat.ofHom χ.toRingHom)).base (IsLocalRing.closedPoint K)
  let V := (P z).toValuationSubring
  have fractions : (V.toSubring : Set L) =
      {y : L | ∃ a b : A, b ∉ p.asIdeal ∧ y = (a : L) * (b : L)⁻¹} := by
    unfold V
    rw [← hPst z, hz]
    exact range_ffEquiv_symm_comp_algebraMap_stalk K t A i hi ιA comm p
  have regular : (c : L) ∈ V.toSubring := by
    rw [← SetLike.mem_coe, fractions]
    exact ⟨c, 1, p.isPrime.one_notMem, by rw [Subalgebra.coe_one, inv_one, mul_one]⟩
  let d := c - algebraMap K A (χ c)
  have vanishes : d ∈ p.asIdeal := by
    unfold p
    erw [Spec.map_base, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, CommRingCat.hom_ofHom]
    change χ d ∈ (IsLocalRing.closedPoint K).asIdeal
    rw [show χ d = 0 by
      unfold d
      rw [map_sub, χ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]]
    exact Ideal.zero_mem _
  refine ⟨regular, V.mem_nonunits_iff_or.mpr ?_⟩
  change (d : L) = 0 ∨ (d : L)⁻¹ ∉ V
  refine or_iff_not_imp_left.mpr fun nz mem => ?_
  have invMem : (d : L)⁻¹ ∈ (V.toSubring : Set L) := mem
  rw [fractions] at invMem
  obtain ⟨a, b, away, ratio⟩ := invMem
  have nzb : (b : L) ≠ 0 := fun h => away ((show b = 0 from Subtype.ext h).symm ▸
    p.asIdeal.zero_mem)
  rw [← div_eq_mul_inv, eq_div_iff nzb] at ratio
  have eq : d * a = b := Subtype.ext (show (d : L) * (a : L) = (b : L) by
    rw [← ratio, mul_inv_cancel_left₀ nz])
  exact away (eq ▸ p.asIdeal.mul_mem_right a vanishes)

theorem coe_mem_and_sub_algebraMap_mem_nonunits_of_range_stalk_eq_iota0
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L) [Fact (t ≠ 0)]
    [FiniteDimensional ↥K⟮t⟯ L]
    (P : closedPoints (glued K t) → Place K L)
    (hPst : ∀ x : closedPoints (glued K t),
      (((gluedFunctionFieldEquiv K t).symm : (glued K t).functionField ≃+* L).toRingHom.comp
          (algebraMap ((glued K t).presheaf.stalk x.val) (glued K t).functionField)).range =
        (P x).toValuationSubring.toSubring)
    (χ : ↥(chartRing K ({t} : Set L)) →ₐ[K] K)
    (z : closedPoints (glued K t))
    (hz : z.val = (ι₀ K t).base ((Spec.map (CommRingCat.ofHom χ.toRingHom)).base
      (IsLocalRing.closedPoint K))) :
    ∀ c : ↥(chartRing K ({t} : Set L)),
      (c : L) ∈ (P z).toValuationSubring ∧
        (c : L) - algebraMap K L (χ c) ∈ (P z).toValuationSubring.nonunits := fun c =>
  chartValueAtCentre K t (chartRing K ({t} : Set L)) (incl₀ K t)
    (fun (a : ↥(chartRing K ({t} : Set L))) =>
      coe_chartIncl K (singleton_subset_pair t) a)
    (ι₀ K t) (ιU_eq K t).symm P hPst χ z hz c

end AlgebraicCurve.CurveModel
