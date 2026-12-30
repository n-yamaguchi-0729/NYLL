/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFiniteLocalizationAtPrimeQuasiFiniteAt
public import Nyll.SchemeTheory.RingTheory.Localization.LocalRingSubSumMemSpanPair

/-!
# Monic polynomial relations over a henselian local base
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HenselianLocalRing_forall_exists_monic_dvd_eval_of_prime_of_not_associated

open IsLocalRing


theorem _root_.HenselianLocalRing.forall_exists_monic_dvd_eval_of_prime_of_not_associated
    {A : Type*} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
    (ϖ : A) (hϖ : maximalIdeal A = Ideal.span {ϖ})
    {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (φ : Polynomial A →+* S) (hφf : φ.EssFiniteType)
    (hm : maximalIdeal S = Ideal.span {φ (Polynomial.C ϖ), φ Polynomial.X})
    (hprime : Prime (φ (Polynomial.C ϖ)))
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a : A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue A a) :
    ∀ p : S, Prime p → ¬ Associated p (φ (Polynomial.C ϖ)) →
      ∀ x : S, ∃ r : Polynomial A, r.Monic ∧ p ∣ (r.map (φ.comp Polynomial.C)).eval x := by
  intro p hp hpϖ x
  let : Algebra A S := (φ.comp Polynomial.C).toAlgebra
  let : Algebra (Polynomial A) S := φ.toAlgebra
  let : IsScalarTower A (Polynomial A) S := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.EssFiniteType (Polynomial A) S := hφf
  let : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A (Polynomial A) S
  let I : Ideal S := Ideal.span {p}
  let Q := S ⧸ I
  let q := Ideal.Quotient.mk I
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (fun h ↦ hp.not_isUnit (Ideal.span_singleton_eq_top.mp h))
  let : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  let : IsLocalHom (algebraMap A S) := by
    apply ((IsLocalRing.local_hom_tfae (algebraMap A S)).out 1 5).mpr
    have hcomp : χ₀.comp (algebraMap A S) = residue A := RingHom.ext hχ₀C
    rw [← hχ₀, RingHom.comap_ker, hcomp, IsLocalRing.ker_residue]
  let : IsLocalHom (algebraMap A Q) := by
    change IsLocalHom (q.comp (algebraMap A S))
    infer_instance
  let : Algebra.EssFiniteType A Q :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ A I) Ideal.Quotient.mk_surjective
  let m := maximalIdeal A
  let J := I ⊔ m.map (algebraMap A S)
  let F := S ⧸ J
  let j := Ideal.Quotient.mk J
  have hJ : J = Ideal.span {p, φ (Polynomial.C ϖ)} := by
    change Ideal.span {p} ⊔ (maximalIdeal A).map (algebraMap A S) = _
    rw [hϖ, Ideal.map_span, Set.image_singleton, Ideal.span_insert]
    rfl
  obtain ⟨n, hn⟩ :=
    IsLocalRing.exists_forall_sub_sum_mem_span_pair_of_prime_of_not_associated ϖ hϖ φ hm hprime χ₀
      hχ₀ hχ₀C p hp hpϖ
  let g : Fin n → F := fun i ↦ (j (φ Polynomial.X)) ^ (i : ℕ)
  have hspan : Submodule.span A (Set.range g) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hn s
    have hs : j s = ∑ i, c i • g i := by
      have hej := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ hc)
      change j (s - ∑ i, φ (Polynomial.C (c i)) * φ Polynomial.X ^ (i : ℕ)) = 0 at hej
      rw [map_sub, sub_eq_zero, map_sum] at hej
      have hterm (i : Fin n) : c i • g i = j (φ (Polynomial.C (c i))) * g i := by
        rw [Algebra.smul_def]
        rfl
      simpa only [hterm, map_mul, map_pow] using hej
    rw [hs]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hF : Module.Finite A F := ⟨hspan ▸ Submodule.fg_span (Set.finite_range g)⟩
  let : Module.Finite A Q := HenselianLocalRing.moduleFinite_of_finite_closedFibre
    (Module.Finite.quotient_quotient_map I m hF)
  obtain ⟨r, hr, hq⟩ := Algebra.IsIntegral.isIntegral (R := A) (q x)
  refine ⟨r, hr, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change q ((r.map (φ.comp Polynomial.C)).eval x) = 0
  rw [Polynomial.eval_map, Polynomial.hom_eval₂]
  exact hq
end HenselianLocalRing_forall_exists_monic_dvd_eval_of_prime_of_not_associated
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
