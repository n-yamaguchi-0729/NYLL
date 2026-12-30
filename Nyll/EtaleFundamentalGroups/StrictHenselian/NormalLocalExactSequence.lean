/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalk
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkStructure
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFractionFieldMap
public import Nyll.EtaleFundamentalGroups.StrictHenselian.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.StrictHenselian.StrictGenericTrivialCover
public import Nyll.EtaleFundamentalGroups.StrictHenselian.StrictGenericNormalizationEtale
public import Nyll.EtaleFundamentalGroups.FiniteEtale.TrivialBaseChangeAlgebra
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCategories.TrivialComposite
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ExactSequence
public import Nyll.SchemeTheory.Normalization.Normal
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.ProCGroups.Presentations.Profinite
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition


/-!
# The normal-local strict-generic fundamental-group sequence

The right map is the actual fraction-field pullback map and the left map
is induced by the actual geometric-stalk fraction-field homomorphism.
Finite étale covers trivialized by the strict generic field extend by their
actual finite étale normalizations. Covers of the original local ring become
trivial through the actual strictly henselian stalk. The existing Galois-category
criterion gives surjectivity, trivial composite and closed normal generation
of the kernel, with the original maps and geometric point retained.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
  [Field Ω] [IsSepClosed Ω] (φ : R →+* Ω) [IsLocalHom φ]

omit [IsLocalRing R] [IsLocalHom φ] in
private theorem strictGeneric_fundamentalGroup_comp_eq_one
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (point : Spec (.of Ω') ⟶
      Spec (.of (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))))) :
    let j : Spec (.of (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))))) ⟶
        Spec (.of (FractionRing R)) :=
      Spec.map (CommRingCat.ofHom (geometricStalkFractionFieldMap φ))
    let r : Spec (.of (FractionRing R)) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
    (fundamentalGroupHom r (point ≫ j)).comp (fundamentalGroupHom j point) = 1 := by
  intro j r
  apply ContinuousMonoidHom.ext
  intro a
  change fundamentalGroupHom r (point ≫ j) (fundamentalGroupHom j point a) = 1
  let A := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let q := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
  let b := Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ))
  have hfactor : q ≫ b = j ≫ r := by
    change Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
        Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ)) =
      Spec.map (CommRingCat.ofHom (geometricStalkFractionFieldMap φ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (geometricStalkFractionFieldMap_algebraMap φ x).symm
  have : Subsingleton π₁ᵉᵗ(point ≫ q) :=
    subsingleton_fundamentalGroup_geometricStalk (Spec.map (CommRingCat.ofHom φ)) (point ≫ q)
  have heta : (point ≫ q) ≫ b = (point ≫ j) ≫ r := by
    rw [Category.assoc, hfactor, ← Category.assoc]
  have hlocal : fundamentalGroupHom q point a = 1 := Subsingleton.elim _ _
  rw [← fundamentalGroupHom_square q b j r hfactor point heta a, hlocal, map_one, map_one]

private theorem strictGeneric_exists_epi_of_trivial
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (point : Spec (.of Ω') ⟶
      Spec (.of (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))))))
    (W : FiniteEtale (Spec (.of (FractionRing R))))
    (hW : ∃ (ι : Type) (_ : Finite ι), Nonempty
      ((∐ fun _ : ι => ⊤_ (FiniteEtale (Spec (.of
        (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))))))) ≅
          (FiniteEtale.pullback (Spec.map
            (CommRingCat.ofHom (geometricStalkFractionFieldMap φ)))).obj W)) :
    ∃ (Z : FiniteEtale (Spec (.of R)))
      (q : (FiniteEtale.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap R (FractionRing R))))).obj Z ⟶ W), Epi q := by
  let j := Spec.map (CommRingCat.ofHom (geometricStalkFractionFieldMap φ))
  have hfixed : ∀ (g : Aut (fiber point))
      (w : (fiber point).obj ((FiniteEtale.pullback j).obj W)), g • w = w :=
    (exists_iso_finite_coproduct_terminal_iff_fixed (F'' := fiber point)
      ((FiniteEtale.pullback j).obj W)).mp hW
  have himage := image_fixed_of_pullback_fiber_fixed j point W hfixed
  obtain ⟨Z, ⟨e⟩⟩ :=
    (fractionCover_normalization_finiteEtale_and_essImage_of_strictGeneric_image_fixed
      φ W point himage).2
  exact ⟨Z, e.hom, inferInstance⟩

/-- The actual fundamental-group sequence for a normal local domain and its
strict generic field. The kernel is the smallest closed normal subgroup
containing the actual strict-generic image. -/
@[stacks 0BSM]
theorem geometricStalk_normalLocal_exactSequence
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (point : Spec (.of Ω') ⟶
      Spec (.of (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ)))))) :
    let j : Spec (.of (FractionRing (geometricStalk (Spec.map (CommRingCat.ofHom φ))))) ⟶
        Spec (.of (FractionRing R)) :=
      Spec.map (CommRingCat.ofHom (geometricStalkFractionFieldMap φ))
    let r : Spec (.of (FractionRing R)) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
    Function.Surjective (fundamentalGroupHom r (point ≫ j)) ∧
      (fundamentalGroupHom r (point ≫ j)).comp (fundamentalGroupHom j point) = 1 ∧
      (fundamentalGroupHom r (point ≫ j)).toMonoidHom.ker =
        ProCGroups.Presentations.Subgroup.closedNormalClosure
          (Set.range (fundamentalGroupHom j point)) := by
  intro j r
  apply ((autHomOfCompIso_exact_sequence_tfae
    (FiniteEtale.pullback r) (FiniteEtale.pullback j)
      (pullbackFiberIso r (point ≫ j)) (pullbackFiberIso j point)).out 3 1).mp
  have : ConnectedSpace (Spec (.of R)) := connectedSpace_spec_of_isLocalRing R
  have : ConnectedSpace (Spec (.of (FractionRing R))) :=
    connectedSpace_spec_of_isLocalRing (FractionRing R)
  let K := FractionRing R
  let x : GeometricPoint (Spec (.of K)) :=
    @GeometricPoint.mk _ (AlgebraicClosure K) inferInstance inferInstance
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  obtain ⟨h⟩ := fullyFaithful_finiteEtaleBaseChange_fractionField R K x
  refine ⟨⟨(equivStacks (Spec (.of R))).fullyFaithfulFunctor.comp
    (h.comp (equivStacks (Spec (.of K))).fullyFaithfulInverse)⟩, ?_, ?_⟩
  · exact (autHomOfCompIso_comp_eq_one_iff
      (FiniteEtale.pullback r) (FiniteEtale.pullback j)
        (pullbackFiberIso r (point ≫ j)) (pullbackFiberIso j point)).mp
          (strictGeneric_fundamentalGroup_comp_eq_one φ point)
  · intro W hW
    exact strictGeneric_exists_epi_of_trivial φ point W hW

end EtaleFundamentalGroups.StrictHenselian
