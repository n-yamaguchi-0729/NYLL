/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Smooth
public import Nyll.ModuliOfCurves.Spaces.LabelMaps

/-!
# Recovering a marked arrow from the underlying family

The inclusion of the smooth genus locus remains faithful after changing
hom universes. Together with discreteness of the labels this lets us
detect a vertical identity on the total presheaf of the curve.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory CategoryTheory.PresheafOfCategories AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g : ℕ)

theorem genusUnderlying_faithful :
    (Curves.underlying (genusInclusion B hZ g)).Faithful := by
  let P : ObjectProperty (CurveFamily B hZ) := IsSmoothH0FamilyOfFibreGenus B hZ g
  let : LocallySmall.{u} (CurveFamily B hZ) := locallySmall_curveFamily B hZ
  exact inferInstanceAs (((ShrinkHoms.inverse P.FullSubcategory ⋙ P.ι ⋙
    ShrinkHoms.functor (CurveFamily B hZ)) ⋙ ShrinkHoms.inverse (CurveFamily B hZ)).Faithful)

theorem smooth_of_unpointed (x : (unpointed B hZ g).val.obj) :
    IsSmoothH0FamilyOfFibreGenus B hZ g ((Curves.underlying (genusInclusion B hZ g)).obj x) := by
  let P : ObjectProperty (CurveFamily B hZ) := IsSmoothH0FamilyOfFibreGenus B hZ g
  let y : P.FullSubcategory := (unpointedEquivalence B hZ g).toEquivalence.inverse.obj x
  exact y.property

variable {n : ℕ}

/-- On the pointed category an arrow over the identity is determined by
the endomorphism of the total presheaf. -/
theorem marked_eq_id_of_total_eq_id
    {E : Markings.El ((Curves.family (genusInclusion B hZ g)).markings (Fin n))}
    (f : E ⟶ E)
    (hb : ((Curves.underlying (genusInclusion B hZ g)).map f.base).baseMap = 𝟙 _)
    (ht : (Curves.family (genusInclusion B hZ g)).total.map f.base = 𝟙 _) :
    f = 𝟙 E := by
  have := genusUnderlying_faithful B hZ g
  apply elements_hom_ext
  change f.base = 𝟙 _
  apply (Curves.underlying (genusInclusion B hZ g)).map_injective
  refine Eq.trans ?_ ((Curves.underlying (genusInclusion B hZ g)).map_id _).symm
  apply CurveFamily.Hom.ext
  · exact hb
  · exact ObjectProperty.hom_ext _ ht

end Nyll.ModuliOfCurves
