/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization

/-!
# Reduction of a rational localization at a closed point

Pass from an arbitrary model of a localization to the scheme stalk itself.
The induced residue homomorphism detects exactly the original prime on
the base ring. Over the integers the triangle of spectra is unique.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Rat.LocalizationAt

private theorem reduction {R : Type} [CommRing R] (s : Spec (CommRingCat.of R))
    [s.asIdeal.IsPrime] (B : Type) [CommRing B] [Algebra R B] [IsLocalization.AtPrime B s.asIdeal] :
    ∃ q : B →+* (Spec (CommRingCat.of R)).residueField s,
      Function.Surjective q ∧ ∀ r : R, q (algebraMap R B r) = 0 ↔ r ∈ s.asIdeal := by
  let O := (Spec (CommRingCat.of R)).presheaf.stalk s
  let : Algebra R O := StructureSheaf.stalkAlgebra R s
  have : IsLocalization.AtPrime O s.asIdeal := StructureSheaf.IsLocalization.to_stalk R s
  let e := IsLocalization.algEquiv s.asIdeal.primeCompl B O
  refine ⟨(IsLocalRing.residue O).comp e.toAlgHom.toRingHom,
    (IsLocalRing.residue_surjective).comp e.surjective, fun r => ?_⟩
  change IsLocalRing.residue O (e (algebraMap R B r)) = 0 ↔ _
  rw [e.commutes, IsLocalRing.residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff O s.asIdeal r

private theorem uniqueBase {B : CommRingCat.{0}} (a b : Spec B ⟶ Spec (CommRingCat.of ℤ)) :
    a = b := by
  have h : Spec.preimage a = Spec.preimage b := CommRingCat.hom_ext (RingHom.ext_int _ _)
  exact (Spec.map_preimage a).symm.trans
    ((congrArg Spec.map h).trans (Spec.map_preimage b))

/-- The residue-field map induced from the rational localization at a prime. -/
theorem exists_specMap_comp_eq_fromSpecResidueField
    (p : ℕ) [Fact p.Prime] (s : Spec (CommRingCat.of ℤ))
    (hs : s.asIdeal = Ideal.span {(p : ℤ)}) :
    ∃ φ : ↥(Rat.LocalizationAt p) →+* (Spec (CommRingCat.of ℤ)).residueField s,
      Function.Surjective φ ∧ φ (p : ↥(Rat.LocalizationAt p)) = 0 ∧
      Spec.map (CommRingCat.ofHom φ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℤ ↥(Rat.LocalizationAt p))) =
        (Spec (CommRingCat.of ℤ)).fromSpecResidueField s := by
  have pointPrime : s.asIdeal.IsPrime := (show PrimeSpectrum ℤ from s).isPrime
  have localize : IsLocalization.AtPrime (Rat.LocalizationAt p) s.asIdeal := by
    have prime : (Ideal.span {(p : ℤ)}).IsPrime := hs ▸ pointPrime
    change IsLocalization s.asIdeal.primeCompl (Rat.LocalizationAt p)
    have same : s.asIdeal.primeCompl = (Ideal.span {(p : ℤ)}).primeCompl := by
      ext z
      simp only [Ideal.mem_primeCompl_iff, hs]
    rw [same]
    exact Rat.LocalizationAt.isLocalization (Fact.out : p.Prime)
  obtain ⟨q, onto, ker⟩ := reduction s (Rat.LocalizationAt p)
  refine ⟨q, onto, ?_, uniqueBase _ _⟩
  have hp : (p : ℤ) ∈ s.asIdeal := by rw [hs]; exact Ideal.mem_span_singleton_self _
  have h := (ker (p : ℤ)).mpr hp
  simpa only [map_natCast] using h

end Rat.LocalizationAt
