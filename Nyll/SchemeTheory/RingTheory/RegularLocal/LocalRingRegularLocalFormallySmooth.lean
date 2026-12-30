/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.UniqueSectionKerEqSpanFormallySmooth
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalRingQuotientNonZeroDivisorAscent
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-! # Parameters of a smooth unramified polynomial neighbourhood of a DVR -/

public section

namespace IsLocalRing

/-- Lift the generator of the closed point along a retraction. Subtracting
the lifted multiple leaves an element of the principal kernel. -/
private theorem liftParameters {A S : Type*} [CommRing A] [CommRing S]
    [IsLocalRing A] [IsLocalRing S] (i : A →+* S) (r : S →+* A)
    (split : Function.LeftInverse r i) (π : A) (t : S)
    (base : maximalIdeal A = Ideal.span {π}) (ker : RingHom.ker r = Ideal.span {t}) :
    maximalIdeal S = Ideal.span {i π, t} := by
  have : IsLocalHom r := IsLocalHom.of_surjective r split.surjective
  rw [← maximalIdeal_comap r, Ideal.span_insert]
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (show r x ∈ Ideal.span {π} by
      rw [← base]
      exact hx)
    have rem : x - i π * i a ∈ Ideal.span {t} := by
      rw [← ker, RingHom.mem_ker, map_sub, map_mul, split π, split a, ha, sub_self]
    exact Submodule.mem_sup.mpr ⟨i π * i a, Ideal.mem_span_singleton.mpr ⟨i a, rfl⟩,
      _, rem, by rw [add_comm, sub_add_cancel]⟩
  · refine sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_) ?_
    · change r (i π) ∈ maximalIdeal A
      rw [split π, base]
      exact Ideal.mem_span_singleton_self _
    · rw [← ker, RingHom.ker_eq_comap_bot]
      exact Ideal.comap_mono bot_le

theorem isRegularLocalRing_of_formallySmooth_of_formallyUnramified_polynomial_of_henselianLocalRing
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A]
    (ϖ : A) (hϖ : maximalIdeal A = Ideal.span {ϖ})
    {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    (φ : Polynomial A →+* S) (hφs : φ.FormallySmooth) (hφu : φ.FormallyUnramified) (hφf :
      φ.EssFiniteType)
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a : A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue A a) (hχ₀t : χ₀ (φ Polynomial.X)
      = 0) :
    IsRegularLocalRing S ∧ ringKrullDim S ≤ 2 ∧
      maximalIdeal S = Ideal.span {φ (Polynomial.C ϖ), φ Polynomial.X} ∧ Prime (φ (Polynomial.C ϖ))
        := by
  let i := φ.comp Polynomial.C
  let t := φ Polynomial.X
  obtain ⟨lift, fiber⟩ :=
    HenselianLocalRing.existsUnique_section_and_ker_eq_span_of_formallySmooth_of_formallyUnramified
      φ hφs hφu hφf χ₀ hχ₀ hχ₀C hχ₀t
  obtain ⟨r, ⟨split, compat, origin⟩, _⟩ := lift 0 (map_zero _)
  have sectionMap : Function.LeftInverse r i := split
  have kernel : RingHom.ker r = Ideal.span {t} := by
    rw [fiber r split compat, origin, map_zero, map_zero, sub_zero]
  have param := liftParameters i r sectionMap ϖ t hϖ kernel
  have ht : t ∈ maximalIdeal S := by
    rw [← hχ₀]
    exact RingHom.mem_ker.mpr hχ₀t
  have nz : t ∈ nonZeroDivisors S := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro zero
    have m : ϖ ∈ maximalIdeal A := hϖ.symm ▸ Ideal.mem_span_singleton_self ϖ
    obtain ⟨g, ⟨_, _, val⟩, _⟩ := lift ϖ ((residue_eq_zero_iff _).mpr m)
    have bad : ϖ = 0 := val.symm.trans ((congrArg g zero).trans (map_zero g))
    exact IsDiscreteValuationRing.not_a_field A (hϖ.trans (Ideal.span_singleton_eq_bot.mpr bad))
  have : IsNoetherianRing S := by
    let : Algebra (Polynomial A) S := φ.toAlgebra
    have : Algebra.EssFiniteType (Polynomial A) S := hφf
    exact Algebra.EssFiniteType.isNoetherianRing (Polynomial A) S
  have reg : IsRegularLocalRing S :=
    RegularLocalRingQuotientAscent.isRegularLocalRing_of_surjective_ker_span_singleton
      r sectionMap.surjective kernel ht nz inferInstance
  have dim : ringKrullDim S = 2 := by
    let e := (Ideal.quotEquivOfEq kernel.symm).trans
      (RingHom.quotientKerEquivOfSurjective sectionMap.surjective)
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors nz ht,
      e.ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one, one_add_one_eq_two]
  refine ⟨reg, dim.le, param, ?_⟩
  have gen : Ideal.ofList [i ϖ, t] = maximalIdeal S := by
    rw [param, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
  refine IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal gen ?_
    (show i ϖ ∈ [i ϖ, t] from List.mem_cons.mpr (.inl rfl))
  change 2 = (maximalIdeal S).spanFinrank
  exact_mod_cast (dim.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm)

end IsLocalRing
