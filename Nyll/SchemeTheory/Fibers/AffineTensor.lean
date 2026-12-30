/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Affine fibre charts

Paste the residue-field comparison square onto the defining fibre square.
The pullback projection onto the source then identifies the prime below
each point of the tensor product spectrum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- The affine fibre square after identifying the residue fields. -/
theorem affineFibreSquare (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    IsPullback
      (f.fiberToSpecResidueField p ≫ Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)
      (f.fiberι p) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) f := by
  intro f
  let u := (Spec (.of R)).fromSpecResidueField p
  have changePoint : IsPullback (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)
      u (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) (𝟙 _) :=
    IsPullback.of_horiz_isIso
      ⟨(Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p).trans
        (Category.comp_id u).symm⟩
  have pasted := (IsPullback.of_hasPullback f u).flip.paste_horiz changePoint
  rw [Category.comp_id] at pasted
  exact pasted

/-- Identify the scheme-theoretic fiber of an affine scheme map with the spectrum of the
residue-field tensor product. -/
noncomputable def affineFiberSpecTensorIso
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p ≅
      Spec (CommRingCat.of (p.asIdeal.Fiber S)) :=
  (affineFibreSquare R S p).isoPullback ≪≫ pullbackSpecIso R p.asIdeal.ResidueField S

/-- The tensor-product inclusion of the target ring corresponds to the original fiber inclusion. -/
theorem affineFiberSpecTensorIso_hom_includeRight
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (p : PrimeSpectrum R) :
    (affineFiberSpecTensorIso R S p).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight
            (R := R) (A := p.asIdeal.ResidueField) (B := S)))) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι p := by
  rw [affineFiberSpecTensorIso, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_snd]
  exact (affineFibreSquare R S p).isoPullback_hom_snd

/-- Comapping the prime of a fiber point along the target-ring inclusion recovers its image
prime. -/
theorem affineFiberSpecTensorIso_point_comap
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (p : PrimeSpectrum R)
    (w : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) :
    (((affineFiberSpecTensorIso R S p).hom w).asIdeal).comap
        (Algebra.TensorProduct.includeRight
          (R := R) (A := p.asIdeal.ResidueField) (B := S)).toRingHom =
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι p w).asIdeal :=
  congrArg (fun f : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p ⟶ Spec (.of S) =>
    (f w).asIdeal) (affineFiberSpecTensorIso_hom_includeRight R S p)

private noncomputable def stalkLocalization {X : Scheme.{u}} {B : Type u} [CommRing B]
    (j : X ⟶ Spec (.of B)) [IsOpenImmersion j] (w : X) :
    X.presheaf.stalk w ≃+* Localization.AtPrime (show PrimeSpectrum B from j w).asIdeal := by
  let T := (Spec (.of B)).presheaf.stalk (j w)
  let : Algebra B T := StructureSheaf.stalkAlgebra B (j w)
  have : IsLocalization.AtPrime T (show PrimeSpectrum B from j w).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B (j w)
  let loc := IsLocalization.algEquiv (show PrimeSpectrum B from j w).asIdeal.primeCompl T
    (Localization.AtPrime (show PrimeSpectrum B from j w).asIdeal)
  exact (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv.symm.trans loc.toRingEquiv

/-- The stalk at a fiber point is the localization of the residue-field tensor product at its
corresponding prime. -/
theorem affineFiberStalk_equiv_localizationAtPrime
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (p : PrimeSpectrum R)
    (w : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) :
    let q : PrimeSpectrum (p.asIdeal.Fiber S) := (affineFiberSpecTensorIso R S p).hom w
    Nonempty
      (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p).presheaf.stalk w ≃+*
        Localization.AtPrime q.asIdeal) := by
  exact ⟨stalkLocalization (B := p.asIdeal.Fiber S) (affineFiberSpecTensorIso R S p).hom w⟩

/-- For an affine point, construct the prime over its original prime and identify its fiber
stalk with the prime localization. -/
theorem exists_prime_comap_eq_and_affineFiberStalk_equiv_localization
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (x : Spec (CommRingCat.of S)) :
    let p : PrimeSpectrum R := Spec.map (CommRingCat.ofHom (algebraMap R S)) x
    ∃ (Q : Ideal (p.asIdeal.Fiber S)) (_ : Q.IsPrime),
      Q.comap (Algebra.TensorProduct.includeRight
        (R := R)
        (A := p.asIdeal.ResidueField)
        (B := S)).toRingHom = x.asIdeal ∧
      Nonempty
        (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber
            (Spec.map (CommRingCat.ofHom (algebraMap R S)) x)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom (algebraMap R S))).asFiber x) ≃+*
          Localization.AtPrime Q) := by
  intro p
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let w := f.asFiber x
  let q : PrimeSpectrum (p.asIdeal.Fiber S) := (affineFiberSpecTensorIso R S p).hom w
  refine ⟨q.asIdeal, q.isPrime, ?_, affineFiberStalk_equiv_localizationAtPrime R S p w⟩
  exact (affineFiberSpecTensorIso_point_comap R S p w).trans
    (congrArg PrimeSpectrum.asIdeal (f.fiberι_asFiber x))
