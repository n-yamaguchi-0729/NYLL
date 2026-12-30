/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.MemPolarDifferentialsHasSimpleResidue

/-! # Exactness of residues on idempotent summands -/

public section

namespace AlgebraicCurve

/-- Restrict a linear map to an idempotent summand. Its kernel inside the
original module is precisely the projection of the full kernel. -/
theorem finrank_range_of_intertwining_projection
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (e : V →ₗ[K] V) (d : W →ₗ[K] W)
    (idem : e ∘ₗ e = e) (square : f ∘ₗ e = d ∘ₗ f) :
    Module.finrank K ↥(LinearMap.range e) =
      Module.finrank K ↥((LinearMap.ker f).map e) +
        Module.finrank K ↥((LinearMap.range f).map d) := by
  let i := (LinearMap.range e).subtype
  have image : LinearMap.range (f ∘ₗ i) = (LinearMap.range f).map d := by
    unfold i
    rw [LinearMap.range_comp, Submodule.range_subtype, ← LinearMap.range_comp, square,
      LinearMap.range_comp]
  have kernel : (LinearMap.ker (f ∘ₗ i)).map i = (LinearMap.ker f).map e := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨i x, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx), ?_⟩
      obtain ⟨y, hy⟩ := x.property
      change e x.val = x.val
      rw [← hy]
      exact LinearMap.congr_fun idem y
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨e x, x, rfl⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (f ∘ₗ e) x = 0
      rw [square, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have dim := (Submodule.equivMapOfInjective i (LinearMap.range e).subtype_injective
    (LinearMap.ker (f ∘ₗ i))).finrank_eq
  rw [kernel] at dim
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ i), image, dim, add_comm]

theorem exists_linearMap_hasSimpleResidue_ker_eq_regular_range_eq_sum_zero_finrank_corner
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (AlgebraicCurve.Place K F)) :
    ∃ res : ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))) →ₗ[K]
        (AlgebraicCurve.Place K F → K),
      (∀ (ω : ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))))
          (v : AlgebraicCurve.Place K F), v ∈ S → v.HasSimpleResidue (ω : Ω[F⁄K]) (res ω v)) ∧
      (∀ (ω : ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))))
          (v : AlgebraicCurve.Place K F), v ∉ S → res ω v = 0) ∧
      (∀ ω : ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))),
          res ω = 0 ↔ (ω : Ω[F⁄K]) ∈ AlgebraicCurve.regularDifferentials K F) ∧
      (∀ r : AlgebraicCurve.Place K F → K,
          r ∈ LinearMap.range res ↔ (∀ v : AlgebraicCurve.Place K F, v ∉ S → r v = 0) ∧ ∑ v ∈ S, r
            v = 0) ∧
      Module.Finite K ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F)))
        ∧
      (∀ (E : ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))) →ₗ[K]
            ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))))
          (ē : (AlgebraicCurve.Place K F → K) →ₗ[K] (AlgebraicCurve.Place K F → K)),
          E ∘ₗ E = E → res ∘ₗ E = ē ∘ₗ res →
          Module.finrank K ↥(LinearMap.range E) =
            Module.finrank K ↥((LinearMap.ker res).map E) + Module.finrank K ↥((LinearMap.range
              res).map ē)) := by
  have finite : Module.Finite K ↥(polarDifferentials K F S) := by
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · rw [Finset.coe_empty, polarDifferentials_empty]
      exact finite_and_finrank_regularDifferentials_eq_genus.1
    · exact (finite_and_finrank_polarDifferentials_eq S nonempty).1
  have outside (ω : ↥(polarDifferentials K F S)) (v : Place K F) (hv : v ∉ S) :
      polarResidues S ω v = 0 := (polarResidues_zero_iff S ω v).mpr ((ω.property v).1 hv)
  refine ⟨polarResidues S, fun ω v _ => polarResidues_spec S ω v, outside, polarResidues_ker S,
    ?_, finite, finrank_range_of_intertwining_projection (polarResidues S)⟩
  intro r
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨outside ω, polarResidues_sum S ω⟩
  · rintro ⟨support, total⟩
    obtain ⟨η, mem, values⟩ :=
      exists_mem_polarDifferentials_forall_hasSimpleResidue_of_sum_eq_zero S r total
    refine ⟨⟨η, mem⟩, ?_⟩
    funext v
    by_cases hv : v ∈ S
    · exact polarResidues_eq S _ (values v hv)
    · exact (outside _ v hv).trans (support v hv).symm

end AlgebraicCurve
