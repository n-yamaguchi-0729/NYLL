/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Unramified.LocalRing
public import StacksFrontier.RingTheory.Etale.QuotientSingletonDifferential
import StacksFrontier.RingTheory.Localization.ClosedPointOfSpecialFibre
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# A generator for local differentials from a maximal ideal
-/

public section

open IsLocalRing Polynomial KaehlerDifferential

namespace RingHom

/-- A parameter complementary to the mapped maximal ideal freely generates the differentials
when the local map is formally smooth and induces a surjection onto the residue field. -/
theorem
  existsUnique_eq_smul_kaehlerDifferential_D_of_formallySmooth_of_maximalIdeal_eq_map_sup_span
    {A : Type} [CommRing A] [IsLocalRing A]
    {S : Type} [CommRing S] [IsLocalRing S]
    (i : A →+* S) (hi : i.FormallySmooth) (hif : i.EssFiniteType)
    (hres : Function.Surjective ((IsLocalRing.residue S).comp i))
    (t : S) (hm : maximalIdeal S = (maximalIdeal A).map i ⊔ Ideal.span {t})
    (ht : t ∉ (maximalIdeal A).map i) :
    let : Algebra A S := i.toAlgebra
    ∀ ω : KaehlerDifferential A S, ∃! s : S, ω = s • KaehlerDifferential.D A S t := by
  intro instAS
  classical
  let B := Polynomial A
  let f : B →ₐ[A] S := Polynomial.aeval t
  let : Algebra B S := f.toRingHom.toAlgebra
  have : IsScalarTower A B S :=
    IsScalarTower.of_algebraMap_eq fun a => (Polynomial.aeval_C t a).symm
  have : Algebra.FormallySmooth A S := hi
  have : Algebra.EssFiniteType A S := hif
  have : Algebra.EssFiniteType B S := .of_comp A B S
  let q := (maximalIdeal S).comap (algebraMap B S)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let L := Localization.AtPrime q
  have hu : ∀ b : q.primeCompl, IsUnit (algebraMap B S b) := by
    intro b
    have hb : (b : B) ∉ q := b.property
    change algebraMap B S (b : B) ∉ maximalIdeal S at hb
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hb
  let g : L →+* S := IsLocalization.lift (M := q.primeCompl) hu
  let : Algebra L S := g.toAlgebra
  have hloc : IsLocalHom (algebraMap L S) :=
    lift_isLocalHom_of_comap (algebraMap B S) q rfl hu
  have : IsScalarTower B L S := IsScalarTower.of_algebraMap_eq fun b =>
    (IsLocalization.lift_eq hu b).symm
  have : IsScalarTower A L S := IsScalarTower.to₁₃₄ A B L S
  have hq : q.map (algebraMap B S) = maximalIdeal S := by
    refine le_antisymm ((Ideal.map_le_iff_le_comap).mpr le_rfl) (hm.trans_le ?_)
    refine sup_le ?_ (Ideal.span_le.mpr ?_)
    · refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
      have he : algebraMap B S (Polynomial.C a) = i a := Polynomial.aeval_C t a
      rw [Ideal.mem_comap, ← he]
      exact Ideal.mem_map_of_mem _ (show Polynomial.C a ∈ q by
        rw [show q = (maximalIdeal S).comap (algebraMap B S) from rfl, Ideal.mem_comap, he, hm]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
    · intro x hx
      have heq : x = t := Set.mem_singleton_iff.mp hx
      subst x
      have he : algebraMap B S (Polynomial.X : B) = t := Polynomial.aeval_X t
      rw [← he]
      exact Ideal.mem_map_of_mem _ (show (Polynomial.X : B) ∈ q by
        rw [show q = (maximalIdeal S).comap (algebraMap B S) from rfl, Ideal.mem_comap, he, hm]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hmax : (maximalIdeal L).map (algebraMap L S) = maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      hq]
  have hκ : Function.Surjective (algebraMap (ResidueField L) (ResidueField S)) := by
    intro y
    obtain ⟨a, ha⟩ := hres y
    refine ⟨residue L (algebraMap A L a), ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← IsScalarTower.algebraMap_apply A L S]
    exact ha
  have : Algebra.IsSeparable (ResidueField L) (ResidueField S) := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := hκ y
    exact isSeparable_algebraMap x
  have : Algebra.EssFiniteType L S := .of_comp B L S
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmax
  have : Algebra.FormallyUnramified B S := .comp B L S
  let d := KaehlerDifferential.D A S t
  have hrange : LinearMap.range (KaehlerDifferential.mapBaseChange A B S) = ⊤ := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact Submodule.eq_top_iff'.mpr fun x => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  have hspan : Submodule.span S {d} = ⊤ := by
    refine top_unique ?_
    rw [← hrange]
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn
    · rename_i s ω
      let b := KaehlerDifferential.polynomialEquiv A ω
      have he : ω = b • KaehlerDifferential.D A B Polynomial.X := by
        rw [← KaehlerDifferential.polynomialEquiv_symm]
        exact ((KaehlerDifferential.polynomialEquiv A).symm_apply_apply ω).symm
      have hx : algebraMap B S (Polynomial.X : B) = t := Polynomial.aeval_X t
      rw [he, KaehlerDifferential.mapBaseChange_tmul, map_smul, KaehlerDifferential.map_D,
        hx, ← IsScalarTower.algebraMap_smul S]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · rename_i x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton S _ d) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hspan]
  have hiLocal : IsLocalHom (algebraMap A S) :=
    ((local_hom_tfae (algebraMap A S)).out 1 3 rfl rfl).mpr (by
      change (maximalIdeal A).map i ≤ maximalIdeal S
      rw [hm]
      exact le_sup_left)
  have hd : d ≠ 0 := by
    intro hd
    have hzero : Subsingleton Ω[S⁄A] := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨s, rfl⟩ := hsurj x
      rw [LinearMap.toSpanSingleton_apply, hd, smul_zero]
    have : Algebra.FormallyUnramified A S := (Algebra.formallyUnramified_iff A S).mpr hzero
    have ht' : t ∈ maximalIdeal S := by
      rw [hm]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    exact ht (Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := S) ▸ ht')
  have hinj : Function.Injective (LinearMap.toSpanSingleton S _ d) := by
    refine LinearMap.injective_toSpanSingleton_of_projective d hspan ?_
    intro q hq c hc hcd
    have hunit : IsUnit (1 - c) :=
      isUnit_one_sub_self_of_mem_nonunits c ((mem_maximalIdeal c).mp (eq_maximalIdeal hq ▸ hc))
    exact hd (hunit.smul_eq_zero.mp (by rw [sub_smul, one_smul, hcd, sub_self]))
  intro ω
  obtain ⟨s, hs⟩ := hsurj ω
  exact ⟨s, hs.symm, fun y hy => hinj (hy.symm.trans hs.symm)⟩

end RingHom
