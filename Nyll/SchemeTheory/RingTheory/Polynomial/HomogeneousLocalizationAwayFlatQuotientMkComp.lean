/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.HomogeneousLocalizationAwayFlatFromZeroRingHomCompAlgebraMap
public import StacksFrontier.RingTheory.GradedAlgebra.NoetherianModel
import StacksFrontier.AlgebraicGeometry.HomogeneousAwayMapCriteria.Basic

/-!
# Flat charts of graded quotients

Use the Stacks quotient grading and identify its chart map by the criterion
for a homogeneous fraction to vanish after localization. Surjectivity follows
from lifting in each degree with no extra power in the denominator.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HomogeneousLocalization_Away_flat_quotientMk_comp_of_forall_flat_piece

universe u v

open HomogeneousLocalization

open Stacks.GradedModel (quotientGrading mk_mem_quotientGrading)

namespace AWAYQUOTSOL

open DirectSum

section Grading

variable {S : Type u} [CommRing S] {A : Type v} [CommRing A] [Algebra S A]
  (𝒜 : ℕ → Submodule S A) [GradedAlgebra 𝒜] (I : Ideal A)

omit [GradedAlgebra 𝒜] in
theorem flat_piece (hflat : ∀ k : ℕ, Module.Flat S (↥(𝒜 k) ⧸ Submodule.comap (𝒜 k).subtype
  (I.restrictScalars S)))
    (k : ℕ) : Module.Flat S (quotientGrading 𝒜 I k) := by
  let projection : 𝒜 k →ₗ[S] quotientGrading 𝒜 I k :=
    ((Ideal.Quotient.mkₐ S I).toLinearMap.comp (𝒜 k).subtype).codRestrict _
      (fun a => mk_mem_quotientGrading (𝒜 := 𝒜) (I := I) a.property)
  have onto : Function.Surjective projection := by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨⟨a, ha⟩, rfl⟩
  have kernel : Submodule.comap (𝒜 k).subtype (I.restrictScalars S) =
      LinearMap.ker projection := by
    refine Submodule.ext fun a => ?_
    rw [LinearMap.mem_ker]
    change a.val ∈ I ↔ projection a = 0
    constructor
    · intro ha
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    · intro ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val ha)
  let comparison := (Submodule.quotEquivOfEq _ _ kernel).trans
    (projection.quotKerEquivOfSurjective onto)
  exact (Module.Flat.equiv_iff comparison).mp (hflat k)

theorem algebraMap_mem (s : S) : algebraMap S A s ∈ 𝒜 0 :=
  (Algebra.algebraMap_eq_smul_one (A := A) s).symm ▸
    (𝒜 0).smul_mem s (SetLike.one_mem_graded 𝒜)

end Grading

section Localise

variable {S : Type u} [CommRing S] {A : Type v} [CommRing A] [Algebra S A]
  (𝒜 : ℕ → Submodule S A) [GradedAlgebra 𝒜] (I : Ideal A) [GradedAlgebra (quotientGrading 𝒜 I)]

/-- The graded ring homomorphism induced by the quotient map. -/
def θ : 𝒜 →+*ᵍ quotientGrading 𝒜 I :=
  { Ideal.Quotient.mk I with
    map_mem := fun ha => mk_mem_quotientGrading (𝒜 := 𝒜) (I := I) ha }
omit [GradedAlgebra 𝒜] [GradedAlgebra (quotientGrading 𝒜 I)] in
theorem θ_apply (a : A) : θ 𝒜 I a = Ideal.Quotient.mk I a := rfl

variable {d : ℕ} {f : A}

/-- The map of homogeneous localizations induced by the graded quotient homomorphism. -/
noncomputable def Φ (f : A) : Away 𝒜 f →+* Away (quotientGrading 𝒜 I) (θ 𝒜 I f) :=
  Away.map (θ 𝒜 I) f

theorem Φ_surjective (hf : f ∈ 𝒜 d) : Function.Surjective (Φ 𝒜 I f) := by
  apply (Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMap_surjective_iff
    (θ 𝒜 I) hf).mpr
  intro n b hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨0, a, ?_, ?_⟩
  · rw [zero_add]
    exact ha
  · rw [pow_zero, one_mul]
    rfl

/-- The homogeneous fractions admitting a numerator in the specified ideal. -/
def G (f : A) : Set (Away 𝒜 f) :=
  {x | ∃ y : NumDenSameDeg 𝒜 (Submonoid.powers f), (y.num : A) ∈ I ∧ HomogeneousLocalization.mk y =
    x}

theorem ker_Φ (hf : f ∈ 𝒜 d) : RingHom.ker (Φ 𝒜 I f) = Ideal.span (G 𝒜 I f) := by
  refine le_antisymm (fun x hx => Ideal.subset_span ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
    obtain ⟨k, killed⟩ :=
      (Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff
        (θ 𝒜 I) hf n a ha).mp hx
    change Ideal.Quotient.mk I (f ^ k * a) = 0 at killed
    have member : f ^ k * a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp killed
    have degree : f ^ k * a ∈ 𝒜 ((n + k) • d) := by
      rw [add_comm n, add_smul]
      exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) ha
    refine ⟨⟨(n + k) • d, ⟨f ^ k * a, degree⟩,
      ⟨f ^ (n + k), SetLike.pow_mem_graded _ hf⟩, ⟨n + k, rfl⟩⟩, member, ?_⟩
    exact Stacks.AlgebraicGeometry.ProjAwayBaseChange.awayMk_mulPow 𝒜 hf n k a ha degree
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, Φ, Away.map, HomogeneousLocalization.map_mk]
    exact HomogeneousLocalization.mk_eq_zero_of_num _
      (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hp))

/-- The base-ring map to the homogeneous localization through the degree-zero projection. -/
noncomputable abbrev φ (f : A) : S →+* Away 𝒜 f :=
  (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
    ((GradedRing.projZeroRingHom' 𝒜).comp (algebraMap S A))

private theorem project_base {B : Type v} [CommRing B] [Algebra S B]
    (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] (s : S) :
    (GradedRing.projZeroRingHom' ℬ (algebraMap S B s) : B) = algebraMap S B s := by
  rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
  exact decompose_of_mem_same ℬ (algebraMap_mem ℬ s)

theorem Φ_comp_φ :
    (Φ 𝒜 I f).comp (φ 𝒜 f) =
      (HomogeneousLocalization.fromZeroRingHom (quotientGrading 𝒜 I)
        (Submonoid.powers (θ 𝒜 I f))).comp
        ((GradedRing.projZeroRingHom' (quotientGrading 𝒜 I)).comp (algebraMap S (A ⧸ I))) := by
  apply RingHom.ext
  intro s
  unfold φ Φ
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    RingHom.comp_apply]
  apply HomogeneousLocalization.val_injective
  let z := GradedRing.projZeroRingHom' 𝒜 (algebraMap S A s)
  let w := GradedRing.projZeroRingHom' (quotientGrading 𝒜 I) (algebraMap S (A ⧸ I) s)
  change (Away.map (θ 𝒜 I) f (HomogeneousLocalization.mk ⟨0, z, 1, one_mem _⟩)).val =
    (HomogeneousLocalization.mk (𝒜 := quotientGrading 𝒜 I)
      (x := Submonoid.powers (θ 𝒜 I f)) ⟨0, w, 1, one_mem _⟩).val
  unfold Away.map
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  change θ 𝒜 I (z : A) = (w : A ⧸ I)
  unfold z w
  rw [project_base, project_base, θ_apply, Ideal.Quotient.mk_algebraMap]

end Localise

end AWAYQUOTSOL

open AWAYQUOTSOL DirectSum in
theorem _root_.HomogeneousLocalization.Away.flat_quotientMk_comp_of_forall_flat_piece
    {S : Type u} [CommRing S] {A : Type v} [CommRing A] [Algebra S A]
    (𝒜 : ℕ → Submodule S A) [GradedAlgebra 𝒜]
    (I : Ideal A) (hI : ∀ a ∈ I, ∀ k : ℕ, (DirectSum.decompose 𝒜 a k : A) ∈ I)
    (hflat : ∀ k : ℕ, Module.Flat S (↥(𝒜 k) ⧸ Submodule.comap (𝒜 k).subtype (I.restrictScalars S)))
    {d : ℕ} (f : A) (hf : f ∈ 𝒜 d) :
    ((Ideal.Quotient.mk (Ideal.span {x : Away 𝒜 f |
          ∃ y : NumDenSameDeg 𝒜 (Submonoid.powers f), (y.num : A) ∈ I ∧ HomogeneousLocalization.mk
            y = x})).comp
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
        ((GradedRing.projZeroRingHom' 𝒜).comp (algebraMap S A)))).Flat := by
  let := Stacks.GradedModel.quotientGradedAlgebra 𝒜 (I := I) (fun k {_} ha => hI _ ha k)
  change ((Ideal.Quotient.mk (Ideal.span (G 𝒜 I f))).comp (φ 𝒜 f)).Flat
  rw [← ker_Φ 𝒜 I hf]
  let e := RingHom.quotientKerEquivOfSurjective (Φ_surjective 𝒜 I hf)
  rw [← RingHom.Flat.comp_iff_of_bijective_left (g := e.toRingHom) e.bijective]
  change ((Φ 𝒜 I f).comp (φ 𝒜 f)).Flat
  rw [Φ_comp_φ]
  exact HomogeneousLocalization.Away.flat_fromZeroRingHom_comp_algebraMap_of_forall_flat
    (quotientGrading 𝒜 I) (flat_piece 𝒜 I hflat) _ ((θ 𝒜 I).map_mem hf)

end HomogeneousLocalization_Away_flat_quotientMk_comp_of_forall_flat_piece
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
