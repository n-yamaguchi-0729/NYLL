/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Degree.DegNeZeroFiniteDimensionalAdjoin
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.FinrankAdjoinEqCardMulMemSpan

/-! # Specialization on a curve over the residue field

The chart can have a kernel in the function field. Localizing the original
chart at its prescribed closed point still gives the correct centre.
-/

public section

namespace AlgebraicCurve

open IsLocalRing Polynomial
open scoped TensorProduct

private theorem place_over_chart {k L C : Type*} [Field k] [Field L] [Algebra k L]
    [CommRing C] (x : L) [FiniteDimensional (IntermediateField.adjoin k {x}) L]
    (φ : C →+* L) (constants : ∀ c : k, algebraMap k L c ∈ φ.range)
    (y : Ideal C) [y.IsPrime] (strict : RingHom.ker φ < y) :
    ∃ V : Place k L, (∀ c, φ c ∈ V.toValuationSubring) ∧
      ∀ c, φ c ∈ V.toValuationSubring.nonunits ↔ c ∈ y := by
  let R := Localization.AtPrime y
  have units (s : y.primeCompl) : IsUnit (φ s) :=
    isUnit_iff_ne_zero.mpr fun eq => s.property (strict.le (RingHom.mem_ker.mpr eq))
  let g : R →+* L := IsLocalization.lift units
  have eval (c : C) : g (algebraMap C R c) = φ c := IsLocalization.lift_eq units c
  have closed (c : C) : ¬ IsUnit (algebraMap C R c) ↔ c ∈ y := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R y c]
  have contains (c : k) : algebraMap k L c ∈ g.range := by
    obtain ⟨a, ha⟩ := constants c
    exact ⟨_, (eval a).trans ha⟩
  obtain ⟨a, ha, nz⟩ := exists_mem_notMem_of_lt strict
  have survives : g (algebraMap C R a) ≠ 0 :=
    fun h => nz (RingHom.mem_ker.mpr ((eval a).symm.trans h))
  obtain ⟨V, inside, center⟩ := Place.exists_center_of_local_map x g contains
    ⟨_, survives, (closed a).mpr ha⟩
  refine ⟨V, fun c => (eval c) ▸ inside (algebraMap C R c), fun c => ?_⟩
  rw [← eval c, center, closed]

private theorem finite_chart {A C k L : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [Field k] [Field L] [Algebra k L] (j : C)
    (fin : Module.Finite (Algebra.adjoin A ({j} : Set C)) C)
    (φ : C →+* L) (σ : A →+* k)
    (eval : ∀ p : A[X], φ (aeval j p) = aeval (φ j) (p.map σ))
    (full : IntermediateField.adjoin k (Set.range φ) = ⊤) :
    FiniteDimensional (IntermediateField.adjoin k {φ j}) L := by
  let E := IntermediateField.adjoin k {φ j}
  let S := Algebra.adjoin A ({j} : Set C)
  have land (s : S) : φ s ∈ E := by
    have h : (s : C) ∈ (aeval (R := A) j).range :=
      Algebra.adjoin_singleton_eq_range_aeval A j ▸ s.property
    obtain ⟨p, hp⟩ := h
    erw [← hp, eval]
    exact IntermediateField.algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _)
  let : Algebra S L := (φ.comp (algebraMap S C)).toAlgebra
  let : Algebra S E := ((φ.comp (algebraMap S C)).codRestrict E.toSubring land).toAlgebra
  have : IsScalarTower S E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : C →ₐ[S] L := { toRingHom := φ, commutes' := fun _ => rfl }
  let m : E ⊗[S] C →ₐ[E] L := Algebra.TensorProduct.lift (Algebra.ofId E L) f
    (fun _ _ => Commute.all _ _)
  have unit (c : C) : m ((1 : E) ⊗ₜ[S] c) = φ c := by
    change algebraMap E L 1 * φ c = _
    rw [map_one, one_mul]
  have : Module.Finite S C := fin
  exact Module.Finite.of_surjective m.toLinearMap
    (tensor_surjective_of_adjoin_range_eq_top m unit full)

theorem exists_place_ringHom_residue_eq_of_isPrime_le_of_forall_aeval_mem
    (A₀ : Type) [CommRing A₀] [IsLocalRing A₀]
    (κ : Type) [Field κ] [IsAlgClosed κ]
    (θ : IsLocalRing.ResidueField A₀ →+* κ) (hθ : Function.Bijective θ)
    (C : Type) [CommRing C] [IsDomain C] [Algebra A₀ C] (j : C)
    (hfin : Module.Finite ↥(Algebra.adjoin A₀ ({j} : Set C)) C)
    (y : Ideal C) (hy : y.IsMaximal)
    (ψ : C →ₐ[A₀] IsLocalRing.ResidueField A₀) (hψ : ∀ c : C, ψ c = 0 ↔ c ∈ y)
    (𝔭 : Ideal C) (h𝔭 : 𝔭.IsPrime) (h𝔭y : 𝔭 ≤ y) (h𝔭ne : 𝔭 ≠ y)
    (h𝔪 : ∀ a ∈ IsLocalRing.maximalIdeal A₀, algebraMap A₀ C a ∈ 𝔭)
    (ht : ∀ f : Polynomial A₀, Polynomial.aeval j f ∈ 𝔭 → ∀ i : ℕ, f.coeff i ∈
      IsLocalRing.maximalIdeal A₀) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : DecidableEq Ω) (_ : Algebra κ Ω)
      (V : Place κ Ω)
      (res : IsLocalRing.ResidueField ↥V.toValuationSubring →+* κ)
      (ρ : C →+* ↥V.toValuationSubring),
      (∀ c : κ, res (algebraMap κ (IsLocalRing.ResidueField ↥V.toValuationSubring) c) = c) ∧
      (∀ a : A₀, ((ρ (algebraMap A₀ C a) : ↥V.toValuationSubring) : Ω) =
        algebraMap κ Ω (θ (IsLocalRing.residue A₀ a))) ∧
      (∀ c : C, res (IsLocalRing.residue ↥V.toValuationSubring (ρ c)) = θ (ψ c)) ∧
      Transcendental κ ((ρ j : ↥V.toValuationSubring) : Ω) ∧
      FiniteDimensional ↥(IntermediateField.adjoin κ ({((ρ j : ↥V.toValuationSubring) : Ω)} : Set
        Ω)) Ω ∧
      (∀ c : C, ((ρ c : ↥V.toValuationSubring) : Ω) = 0 ↔ c ∈ 𝔭) := by
  classical
  let D := C ⧸ 𝔭
  let L := FractionRing D
  let φ := (algebraMap D L).comp (Ideal.Quotient.mk 𝔭)
  have zero (c : C) : φ c = 0 ↔ c ∈ 𝔭 := by
    rw [show φ c = algebraMap D L (Ideal.Quotient.mk 𝔭 c) from rfl,
      map_eq_zero_iff _ (IsFractionRing.injective D L), Ideal.Quotient.eq_zero_iff_mem]
  let e := RingEquiv.ofBijective θ hθ
  let σ := θ.comp (residue A₀)
  have onto : Function.Surjective σ := hθ.surjective.comp IsLocalRing.residue_surjective
  let base : ResidueField A₀ →+* L := Ideal.Quotient.lift (maximalIdeal A₀)
    (φ.comp (algebraMap A₀ C)) (fun a ha => (zero _).mpr (h𝔪 a ha))
  let alg : Algebra κ L := (base.comp e.symm.toRingHom).toAlgebra
  have scalar (a : A₀) : φ (algebraMap A₀ C a) = algebraMap κ L (σ a) :=
    congrArg base (e.symm_apply_apply (residue A₀ a)).symm
  have eval (p : A₀[X]) : φ (aeval j p) = aeval (φ j) (p.map σ) := by
    have eq : φ.comp (algebraMap A₀ C) = (algebraMap κ L).comp σ := RingHom.ext scalar
    rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂, eq]
  have tr : Transcendental κ (φ j) := by
    rintro ⟨p, ne, vanishes⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective σ onto p
    have mem := (zero _).mp ((eval q).trans vanishes)
    apply ne
    ext i
    rw [coeff_map, coeff_zero]
    change θ (residue A₀ (q.coeff i)) = 0
    rw [(residue_eq_zero_iff _).mpr (ht q mem i), map_zero]
  have full : IntermediateField.adjoin κ (Set.range φ) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (IntermediateField.subset_adjoin κ _ ⟨r, rfl⟩)
      (IntermediateField.subset_adjoin κ _ ⟨s, rfl⟩)
  have fin := finite_chart j hfin φ σ eval full
  have constants (c : κ) : algebraMap κ L c ∈ φ.range := by
    obtain ⟨a, rfl⟩ := onto c
    exact ⟨_, scalar a⟩
  have strict : RingHom.ker φ < y := by
    rw [show RingHom.ker φ = 𝔭 from Ideal.ext fun c => (RingHom.mem_ker).trans (zero c)]
    exact lt_of_le_of_ne h𝔭y h𝔭ne
  obtain ⟨V, inside, center⟩ := place_over_chart (φ j) φ constants y strict
  let ρ := φ.codRestrict V.toValuationSubring.toSubring inside
  have bij := Place.deg_eq_one_iff_surjective_algebraMap_residueField V |>.mp
    (Place.deg_eq_one_of_isAlgClosed V (Place.deg_ne_zero_of_finiteDimensional_adjoin (φ j) tr V))
  let r := RingEquiv.ofBijective (algebraMap κ V.ResidueField)
    ⟨(algebraMap κ V.ResidueField).injective, bij⟩
  refine ⟨L, inferInstance, inferInstance, alg, V, r.symm.toRingHom, ρ,
    fun c => r.symm_apply_apply c, scalar, ?_, tr, fin, zero⟩
  intro c
  apply r.injective
  change r (r.symm (residue _ (ρ c))) = _
  rw [RingEquiv.apply_symm_apply]
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := A₀) (ψ c)
  have mem : c - algebraMap A₀ C a ∈ y := by
    rw [← hψ, map_sub, ψ.commutes a, show algebraMap A₀ (ResidueField A₀) a = residue A₀ a
      from rfl, ha, sub_self]
  have restricted : ρ (algebraMap A₀ C a) = algebraMap κ V.toValuationSubring (θ (ψ c)) := by
    apply Subtype.ext
    rw [Place.coe_algebraMap, ← ha]
    exact scalar a
  have vanish : residue V.toValuationSubring (ρ (c - algebraMap A₀ C a)) = 0 := by
    rw [residue_eq_zero_iff, ← V.toValuationSubring.coe_mem_nonunits_iff]
    exact (center _).mpr mem
  rw [map_sub, restricted, map_sub, sub_eq_zero] at vanish
  exact vanish

end AlgebraicCurve
