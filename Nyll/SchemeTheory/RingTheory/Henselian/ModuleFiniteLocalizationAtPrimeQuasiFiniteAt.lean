/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import StacksFrontier.RingTheory.Henselian.QuasiFinite

/-! # Finiteness of localizations at quasi-finite points -/

@[expose] public section

universe u v

/-- Finiteness of a quotient by a sum of ideals transfers to the corresponding double quotient. -/
theorem Module.Finite.quotient_quotient_map
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) (J : Ideal R)
    (h : Module.Finite R (S ⧸ (I ⊔ J.map (algebraMap R S)))) :
    Module.Finite R ((S ⧸ I) ⧸ J.map (algebraMap R (S ⧸ I))) := by
  have hmap : (J.map (algebraMap R S)).map (Ideal.Quotient.mk I) =
      J.map (algebraMap R (S ⧸ I)) := by
    rw [Ideal.map_map]
    rfl
  rw [← hmap]
  let : Module.Finite R (S ⧸ (I ⊔ J.map (algebraMap R S))) := h
  exact Module.Finite.equiv
    (DoubleQuot.quotQuotEquivQuotSupₐ R I (J.map (algebraMap R S))).symm.toLinearEquiv

/-- The localization at a quasi-finite prime over the closed point is finite. -/
theorem HenselianLocalRing.moduleFinite_localization_atPrime_of_quasiFiniteAt
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (q : Ideal S) [q.IsPrime] (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    [Algebra.QuasiFiniteAt R q] : Module.Finite R (Localization.AtPrime q) := by
  let : q.LiesOver (IsLocalRing.maximalIdeal R) := ⟨hq.symm⟩
  exact ((HenselianLocalRing.henselianLocalRing_and_finite_of_finite_of_quasiFiniteAt.{u, v, v}
    R).2.2.1 S inferInstance q inferInstance (Localization.AtPrime q)).2

open IsLocalRing in
/-- An essentially finite type local algebra over a henselian local ring is finite
if its closed fibre is finite. -/
theorem HenselianLocalRing.moduleFinite_of_finite_closedFibre
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
    [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (hfinite : Module.Finite R (S ⧸ (maximalIdeal R).map (algebraMap R S))) :
    Module.Finite R S := by
  obtain ⟨T, M, hT, hM⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra (R := R) (S := S)).mp inferInstance
  let : Algebra.FiniteType R T := hT
  let : IsLocalization M S := hM
  let q : Ideal T := (maximalIdeal S).comap T.val
  let : q.IsPrime := Ideal.comap_isPrime (maximalIdeal S) T.val.toRingHom
  have hle : M ≤ q.primeCompl := by
    intro a ha hqa
    exact (mem_maximalIdeal _).mp (Ideal.mem_comap.mp hqa)
      (IsLocalization.map_units (M := M) S ⟨a, ha⟩)
  let : IsLocalization q.primeCompl S := by
    refine IsLocalization.of_le (M := M) (S := S) q.primeCompl hle fun a ha => ?_
    by_contra hu
    exact ha (Ideal.mem_comap.mpr ((mem_maximalIdeal (algebraMap T S a)).mpr hu))
  have hUnder : q.under R = maximalIdeal R := by
    ext r
    change T.val (algebraMap R T r) ∈ maximalIdeal S ↔ r ∈ maximalIdeal R
    rw [T.val.commutes]
    change r ∈ (maximalIdeal S).comap (algebraMap R S) ↔ r ∈ maximalIdeal R
    rw [IsLocalRing.maximalIdeal_comap]
  let L := Localization.AtPrime q
  let e : L ≃ₐ[R] S := (IsLocalization.algEquiv q.primeCompl L S).restrictScalars R
  let J : Ideal L := (q.under R).map (algebraMap R L)
  let K : Ideal S := (maximalIdeal R).map (algebraMap R S)
  have hMap : e.toRingHom.comp (algebraMap R L) = algebraMap R S :=
    RingHom.ext e.commutes
  have hJ : K = J.map e.toRingHom := by
    simp only [J, K, hUnder, Ideal.map_map, hMap]
  let eQ : (L ⧸ J) ≃ₐ[R] (S ⧸ K) := Ideal.quotientEquivAlg J K e hJ
  let : Module.Finite R (S ⧸ K) := hfinite
  let : Module.Finite R (L ⧸ J) := Module.Finite.equiv eQ.symm.toLinearEquiv
  let : Algebra.WeaklyQuasiFiniteAt R q :=
    (Algebra.weaklyQuasiFiniteAt_iff (R := R) q).mpr (by
      change Algebra.QuasiFinite R (L ⧸ J)
      exact ⟨fun p _ ↦ Module.Finite.base_change R p.ResidueField (L ⧸ J)⟩)
  let : Algebra.QuasiFiniteAt R q := Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt (R := R) q
  let : Module.Finite R L :=
    HenselianLocalRing.moduleFinite_localization_atPrime_of_quasiFiniteAt (R := R) q hUnder
  exact Module.Finite.equiv e.toLinearEquiv
