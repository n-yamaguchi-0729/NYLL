/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.RingHom.EssFiniteType
public import Nyll.SchemeTheory.RingTheory.Smooth.SmoothDifferentialGeneratorMappedIdeal
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallySmoothFormallySmoothFormallyUnramifiedAeval

/-!
# Ring Hom formally Smooth and formally Unramified eval2 Ring Hom of maximal Ideal eq span
pair
-/

@[expose] public section

open IsLocalRing RingHom in
/-- The mapped-ideal criterion for a DVR uniformizer and one additional parameter. -/
theorem
  RingHom.existsUnique_eq_smul_kaehlerDifferential_D_of_formallySmooth_of_maximalIdeal_eq_span_pair
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (ϖ : A) (hϖ : maximalIdeal A = Ideal.span {ϖ})
    {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    (i : A →+* S) (hi : i.FormallySmooth) (hif : i.EssFiniteType)
    (hres : Function.Surjective ((IsLocalRing.residue S).comp i))
    (t : S) (hm : maximalIdeal S = Ideal.span {i ϖ, t}) (ht : t ∉ Ideal.span {i ϖ}) :
    let : Algebra A S := i.toAlgebra
    ∀ ω : KaehlerDifferential A S, ∃! s : S, ω = s • KaehlerDifferential.D A S t := by
  have hmap : (maximalIdeal A).map i = Ideal.span {i ϖ} := by
    rw [hϖ, Ideal.map_span, Set.image_singleton]
  refine
    existsUnique_eq_smul_kaehlerDifferential_D_of_formallySmooth_of_maximalIdeal_eq_map_sup_span
      i hi hif hres t ?_ ?_
  · rwa [hmap, ← Ideal.span_insert]
  · rwa [hmap]

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace RingHom_formallySmooth_and_formallyUnramified_eval2RingHom_of_maximalIdeal_eq_span_pair

open IsLocalRing

open _root_.RingHom
  (existsUnique_eq_smul_kaehlerDifferential_D_of_formallySmooth_of_maximalIdeal_eq_span_pair) in
theorem
  _root_.RingHom.formallySmooth_and_formallyUnramified_eval2RingHom_of_maximalIdeal_eq_span_pair
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (ϖ : A) (hϖ : maximalIdeal A = Ideal.span {ϖ})
    {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    (i : A →+* S) (hi : i.FormallySmooth) (hif : i.EssFiniteType)
    (hres : Function.Surjective ((IsLocalRing.residue S).comp i))
    (t : S) (hm : maximalIdeal S = Ideal.span {i ϖ, t}) (ht : t ∉ Ideal.span {i ϖ}) :
    (Polynomial.eval₂RingHom i t).FormallySmooth ∧ (Polynomial.eval₂RingHom i t).FormallyUnramified
      ∧
      (Polynomial.eval₂RingHom i t).EssFiniteType := by
  let φ := Polynomial.eval₂RingHom i t
  have hcomp : φ.comp Polynomial.C = i :=
    RingHom.ext fun a => Polynomial.eval₂_C i t (a := a)
  have hfinite : φ.EssFiniteType :=
    RingHom.EssFiniteType.of_comp Polynomial.C (hcomp.symm ▸ hif)
  have hgen :=
    existsUnique_eq_smul_kaehlerDifferential_D_of_formallySmooth_of_maximalIdeal_eq_span_pair
      ϖ hϖ i hi hif hres t hm ht
  exact (RingHom.formallySmooth_and_formallyUnramified_eval2RingHom_of_existsUnique_eq_smul_D
    i hi t hgen).elim fun hs hu => ⟨hs, hu, hfinite⟩

end RingHom_formallySmooth_and_formallyUnramified_eval2RingHom_of_maximalIdeal_eq_span_pair
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
