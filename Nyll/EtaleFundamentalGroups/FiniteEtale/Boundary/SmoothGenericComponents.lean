/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverGenericComponents
public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.FiniteEtale.GenericFiber.SmoothConnectedCovers
public import Nyll.SchemeTheory.Divisors.SmoothIrreducibleComponents
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Generic fibers of smooth boundary components in finite étale covers

The reduced irreducible components of a finite étale cover have geometrically integral generic
fibers under the smoothness and connectedness hypotheses over the integers. The same criterion
applies after pulling back an effective Cartier divisor.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.FiniteEtale

attribute [local instance] uliftIntegerBaseIsDomain uliftIntegerBaseIsNoetherian
  uliftIntegerBaseIsIntegrallyClosed

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

local instance integerBaseSectionsIsDomain :
    IsDomain Γ(Spec (CommRingCat.of (ULift.{u} ℤ)), ⊤) :=
    Function.Injective.isDomain (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).commRingCatIsoToRingEquiv.injective

local instance integerBaseSectionsIsIntegrallyClosed :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of (ULift.{u} ℤ)), ⊤) :=
    IsIntegrallyClosed.of_equiv
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).symm.commRingCatIsoToRingEquiv

/-- The reduced components of a finite étale cover of a smooth arithmetic scheme have
geometrically integral generic fibers. -/
theorem geometricallyIntegral_genericFiber_of_smooth_integer_cover_component :
    ∀ (E : Scheme.{u}),
      Smooth (specULiftZIsTerminal.from E) →
      LocallyOfFiniteType (specULiftZIsTerminal.from E) →
      QuasiCompact (specULiftZIsTerminal.from E) →
      Surjective (specULiftZIsTerminal.from E) →
      GeometricallyConnected
        ((specULiftZIsTerminal.from E).fiberToSpecResidueField
          (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ))))) →
      ∀ (T : FiniteEtale E) (Z : Set T.left)
        (hZ : Z ∈ irreducibleComponents T.left),
        GeometricallyIntegral
          ((T.left.reducedIrreducibleComponentι Z hZ ≫ T.hom ≫
            specULiftZIsTerminal.from E).fiberToSpecResidueField
            (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ))))) := by
  intro E hsm _ hqc hsurj hgc T Z hZ
  let : Smooth (specULiftZIsTerminal.from E) := hsm
  let : QuasiCompact (specULiftZIsTerminal.from E) := hqc
  let : Surjective (specULiftZIsTerminal.from E) := hsurj
  let : GeometricallyConnected
      ((specULiftZIsTerminal.from E).fiberToSpecResidueField
        (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ))))) := hgc
  let i : T.left.reducedIrreducibleComponent Z hZ ⟶ T.left :=
    T.left.reducedIrreducibleComponentι Z hZ
  let : IsFiniteEtale i :=
    Scheme.reducedIrreducibleComponentι_isFiniteEtale_of_smooth
      (T.hom ≫ specULiftZIsTerminal.from E) Z hZ
  let C : FiniteEtale E := FiniteEtale.mk (i ≫ T.hom)
  let : ConnectedSpace C.left := inferInstanceAs
    (ConnectedSpace (T.left.reducedIrreducibleComponent Z hZ))
  have hcomp : C.hom ≫ specULiftZIsTerminal.from E =
      T.left.reducedIrreducibleComponentι Z hZ ≫ T.hom ≫ specULiftZIsTerminal.from E :=
    Category.assoc _ _ _
  have hgi :=
    (open _root_.EtaleFundamentalGroups in
      geometricallyIntegral_genericFiber_of_connected_finiteEtale_over_smooth_integers
        (specULiftZIsTerminal.from E) C)
  rw [hcomp] at hgi
  exact hgi

/-- Smoothness of the generic boundary components over the integers gives geometric
integrality after every connected finite étale cover. -/
theorem hasGeometricallyIntegralGenericComponentsAfterCovers_of_smooth :
    ∀ (X : Scheme.{u}) [ConnectedSpace X] [IsLocallyNoetherian X]
      (D : X.EffectiveCartierDivisor),
      IsHorizontal D →
      (∀ (Z : Set D.val.subscheme) (hZ : Z ∈ irreducibleComponents D.val.subscheme),
        Smooth (D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ) ∧
        LocallyOfFiniteType (D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ) ∧
        QuasiCompact (D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ) ∧
        Surjective (D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ) ∧
        GeometricallyConnected
          ((D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ).fiberToSpecResidueField
            (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ)))))) →
      HasGeometricallyIntegralGenericComponentsAfterCovers D := by
  intro X _ _ D _ hD Y _ Z hZ
  obtain ⟨W, hW, himage⟩ :=
    D.val.exists_irreducibleComponent_image_comapSubschemeTo_eq Y.hom Z hZ
  obtain ⟨hsm, _, hqc, hsurj, hgc⟩ := hD W hW
  let E : Scheme.{u} := D.val.subscheme.reducedIrreducibleComponent W hW
  let p : E ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    D.val.componentToBase (specULiftZIsTerminal.from X) W hW
  let : Smooth p := hsm
  let : QuasiCompact p := hqc
  let : Surjective p := hsurj
  let : GeometricallyConnected
      (p.fiberToSpecResidueField (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ))))) := hgc
  let f : (D.val.comap Y.hom).subscheme ⟶ D.val.subscheme := D.val.comapSubschemeTo Y.hom
  let c : (D.val.comap Y.hom).subscheme.reducedIrreducibleComponent Z hZ ⟶ E :=
    (D.val.comap Y.hom).subscheme.reducedIrreducibleComponentMap f Z hZ W hW himage
  let : Smooth (D.val.subscheme.reducedIrreducibleComponentι W hW ≫
      D.val.subschemeι ≫ specULiftZIsTerminal.from X) := hsm
  let : IsFiniteEtale c :=
    Scheme.reducedIrreducibleComponentMap_isFiniteEtale_of_smooth
      f (D.val.subschemeι ≫ specULiftZIsTerminal.from X) Z hZ W hW himage
  let C : FiniteEtale E := FiniteEtale.mk c
  let : ConnectedSpace C.left := inferInstanceAs
    (ConnectedSpace ((D.val.comap Y.hom).subscheme.reducedIrreducibleComponent Z hZ))
  have hbase :
      (D.val.comap Y.hom).componentToBase (specULiftZIsTerminal.from Y.left) Z hZ = c ≫ p := by
    rw [show specULiftZIsTerminal.from Y.left =
      Y.hom ≫ specULiftZIsTerminal.from X from specULiftZIsTerminal.hom_ext _ _]
    exact D.val.componentToBase_comap_eq Y.hom (specULiftZIsTerminal.from X) Z hZ W hW himage
  change GeometricallyIntegral
    (((D.val.comap Y.hom).componentToBase
      (specULiftZIsTerminal.from Y.left) Z hZ).fiberToSpecResidueField
      (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ)))))
  rw [hbase]
  exact (open _root_.EtaleFundamentalGroups in
    geometricallyIntegral_genericFiber_of_connected_finiteEtale_over_smooth_integers p C)

end EtaleFundamentalGroups.CartierBoundary
