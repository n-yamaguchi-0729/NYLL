/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.DualNumberSpace
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyOverField
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectOverField
public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordOpenSubstackOfPoints
public import StacksFrontier.AlgebraicGeometry.Stacks.IsomPresheafFiniteType

/-!
# A geometric criterion for the Deligne–Mumford property

For an algebraic stack over the integers, check infinitesimal
automorphisms only at objects of the fibers over algebraically closed
fields. The isomorphism sheaves are locally of finite type by 04XR.
An open condition on the stack can be checked after refining the field
of a representative of each point, as in 0E7A.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Stack

universe u w

variable {B : BigFppfSite.{u}} {hZ : B.Contains integerBase}
  (A : AlgebraicStacks.{u, w} B integerBase hZ)

/-- Only the actual reduction map on automorphisms is tested. The finite type
hypothesis on the stabilizer follows from algebraicity. -/
theorem DM_of_injective_reduction
    (hinj : ∀ (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
      (hD : B.Contains (Spec (.of (DualNumber k))))
      (x : A.val.val.p.Fiber (integerSiteObject B hZ hk)),
      Function.Injective ((isomSpace B integerBase hZ A.val (integerSiteObject B hZ hk) x x).map
        (reduction hk hD).op)) :
    IsDeligneMumfordStack.{u, w} B integerBase hZ A.val.val := by
  have : A.val.val.p.IsFibered := A.val.property.isFibered
  let U : OpenSubstack A := OpenSubstack.ofIsOpen B integerBase hZ Set.univ
    (@isOpen_univ _ (pointTopology B integerBase hZ A.val))
  refine existsEtalePresentationOfIsAbsolutelyDM B integerBase hZ B.contains_terminal A
    ((isAbsolutelyDM_iff_forall_automorphismLocus B integerBase hZ B.contains_terminal A).mpr
      fun z => OpenSubstack.property_le_automorphismLocus_of_fieldValuedPoint B integerBase hZ
        U ?_ z (fun _ _ => Set.mem_univ _))
  intro t _
  obtain ⟨y, hy, ⟨a⟩⟩ := FieldValuedPoint.exists_isAlgClosed_hom B integerBase hZ t
  have hk := contains_spectrum_fieldValuedPoint B integerBase hZ y
  have hspec : spectrumSiteObject B integerBase hZ y = integerSiteObject B hZ hk :=
    congrArg Over.mk (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))
  let β : integerSiteObject B hZ hk ⟶ y.base :=
    eqToHom hspec.symm ≫ (spectrumSiteObjectIso B integerBase hZ y).hom
  obtain ⟨z, φ, hφ⟩ := A.val.property.exists_lift β y.obj y.over
  have hz : A.val.val.p.obj z = integerSiteObject B hZ hk :=
    IsHomLift.domain_eq _ β φ
  let x : A.val.val.p.Fiber (integerSiteObject B hZ hk) := ⟨z, hz⟩
  let q : FieldValuedPoint B integerBase hZ A.val.val :=
    { carrier := y.carrier, base := integerSiteObject B hZ hk, isSpec := Iso.refl _,
      obj := z, «over» := hz }
  refine ⟨q, ⟨φ ≫ a⟩, ?_⟩
  refine (holdsOnEveryEtaleChart_isomSpaceOver_hom_iff B integerBase hZ A _
    (integerSiteObject B hZ hk) x x).mpr ?_
  have hD : B.Contains (Spec (.of (DualNumber y.carrier))) := by
    have := finitePresentation_dualNumber y.carrier
    have : LocallyOfFiniteType (dualNumberToBase y.carrier) :=
      locallyOfFiniteType_specMap_algebraMap y.carrier (DualNumber y.carrier)
    exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (dualNumberToBase y.carrier) hk
  exact unramified hk hD _
    (isLocallyOfFiniteType_isomPresheaf B integerBase hZ A.val A.property _ x x)
    (hinj y.carrier hk hD x)

end Nyll.ModuliOfCurves.Infinitesimal
